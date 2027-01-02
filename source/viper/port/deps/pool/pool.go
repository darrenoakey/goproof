// Stand-in for org.apache.commons.pool2 as used by Viper. The API is documented in API.md.
//
// Source: deps pool (library stand-in, not a Viper source file)

package pool

import "sync"

// PooledObject wraps a pooled object (DefaultPooledObject).
type PooledObject[T any] struct {
	object T
}

func NewDefaultPooledObject[T any](object T) *PooledObject[T] {
	return &PooledObject[T]{object: object}
}

func (p *PooledObject[T]) GetObject() T {
	return p.object
}

// PooledObjectFactory creates objects for a pool (BasePooledObjectFactory).
type PooledObjectFactory[T any] interface {
	Create() T
	Wrap(object T) *PooledObject[T]
}

type synchronizedPooledFactory[T any] struct {
	mu      sync.Mutex
	factory PooledObjectFactory[T]
}

// SynchronizedPooledFactory serialises Create and Wrap (PoolUtils.synchronizedPooledFactory).
func SynchronizedPooledFactory[T any](factory PooledObjectFactory[T]) PooledObjectFactory[T] {
	return &synchronizedPooledFactory[T]{factory: factory}
}

func (s *synchronizedPooledFactory[T]) Create() T {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.factory.Create()
}

func (s *synchronizedPooledFactory[T]) Wrap(object T) *PooledObject[T] {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.factory.Wrap(object)
}

// GenericObjectPoolConfig holds the pool limits (GenericObjectPoolConfig).
type GenericObjectPoolConfig struct {
	maxTotal           int
	maxIdle            int
	blockWhenExhausted bool
}

func NewGenericObjectPoolConfig() *GenericObjectPoolConfig {
	return &GenericObjectPoolConfig{maxTotal: 8, maxIdle: 8, blockWhenExhausted: true}
}

func (c *GenericObjectPoolConfig) SetMaxTotal(n int)            { c.maxTotal = n }
func (c *GenericObjectPoolConfig) GetMaxTotal() int             { return c.maxTotal }
func (c *GenericObjectPoolConfig) SetMaxIdle(n int)             { c.maxIdle = n }
func (c *GenericObjectPoolConfig) GetMaxIdle() int              { return c.maxIdle }
func (c *GenericObjectPoolConfig) SetBlockWhenExhausted(b bool) { c.blockWhenExhausted = b }
func (c *GenericObjectPoolConfig) GetBlockWhenExhausted() bool  { return c.blockWhenExhausted }

// ObjectPool is the pool interface (ObjectPool[T]).
type ObjectPool[T any] interface {
	AddObjects(count int)
	BorrowObject() T
	ReturnObject(object T)
	Close()
}

// GenericObjectPool is the bounded pool (GenericObjectPool[T]).
type GenericObjectPool[T any] struct {
	factory PooledObjectFactory[T]
	config  *GenericObjectPoolConfig
	mu      sync.Mutex
	cond    *sync.Cond
	idle    []T
	total   int
	closed  bool
}

func NewGenericObjectPool[T any](factory PooledObjectFactory[T], config *GenericObjectPoolConfig) *GenericObjectPool[T] {
	p := &GenericObjectPool[T]{factory: factory, config: config}
	p.cond = sync.NewCond(&p.mu)
	return p
}

// createCounted creates one object for a slot already reserved in total.
// If creation fails, the slot is released before the panic propagates.
func (p *GenericObjectPool[T]) createCounted() T {
	created := false
	defer func() {
		if !created {
			p.mu.Lock()
			p.total--
			p.cond.Signal()
			p.mu.Unlock()
		}
	}()
	object := p.factory.Create()
	created = true
	return object
}

func (p *GenericObjectPool[T]) BorrowObject() T {
	p.mu.Lock()
	for {
		if p.closed {
			p.mu.Unlock()
			panic("Pool not open")
		}
		if n := len(p.idle); n > 0 {
			object := p.idle[n-1]
			p.idle = p.idle[:n-1]
			p.mu.Unlock()
			return object
		}
		if p.total < p.config.maxTotal {
			p.total++
			p.mu.Unlock()
			return p.createCounted()
		}
		if !p.config.blockWhenExhausted {
			p.mu.Unlock()
			panic("Pool exhausted")
		}
		p.cond.Wait()
	}
}

func (p *GenericObjectPool[T]) ReturnObject(object T) {
	p.mu.Lock()
	defer p.mu.Unlock()
	if p.closed {
		p.total--
		return
	}
	if len(p.idle) < p.config.maxIdle {
		p.idle = append(p.idle, object)
	} else {
		p.total--
	}
	p.cond.Signal()
}

func (p *GenericObjectPool[T]) AddObjects(count int) {
	for i := 0; i < count; i++ {
		p.mu.Lock()
		if p.closed {
			p.mu.Unlock()
			panic("Pool not open")
		}
		if p.total >= p.config.maxTotal {
			p.mu.Unlock()
			return
		}
		p.total++
		p.mu.Unlock()
		p.ReturnObject(p.createCounted())
	}
}

func (p *GenericObjectPool[T]) Close() {
	p.mu.Lock()
	defer p.mu.Unlock()
	if p.closed {
		return
	}
	p.closed = true
	p.total -= len(p.idle)
	p.idle = nil
	p.cond.Broadcast()
}
