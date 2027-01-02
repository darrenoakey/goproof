# deps/pool — stand-in for org.apache.commons.pool2 (object pool)

Go package `pool` at import path `gobra-direct/viper/deps/pool`.
Used only by `silicon/src/main/scala/verifier/VerificationPoolManager.scala` (package `org.apache.commons.pool2`).

## Mapping

| Scala / Java | Go |
|---|---|
| `GenericObjectPoolConfig[T]()` | `pool.NewGenericObjectPoolConfig()` returns `*GenericObjectPoolConfig` (non-generic; defaults: maxTotal 8, maxIdle 8, blockWhenExhausted true) |
| `setMaxTotal` / `getMaxTotal` | `SetMaxTotal(int)` / `GetMaxTotal() int` |
| `setMaxIdle` / `getMaxIdle` | `SetMaxIdle(int)` / `GetMaxIdle() int` |
| `setBlockWhenExhausted(b)` | `SetBlockWhenExhausted(bool)` |
| `new GenericObjectPool[T](factory, config)` | `pool.NewGenericObjectPool[T](factory, config) *GenericObjectPool[T]` |
| `ObjectPool[T]` (interface type of the field) | `pool.ObjectPool[T]` interface: `AddObjects(int)`, `BorrowObject() T`, `ReturnObject(T)`, `Close()` |
| `pool.addObjects(n)` | `AddObjects(n int)` |
| `borrowObject()` / `returnObject(o)` / `close()` | `BorrowObject() T` / `ReturnObject(T)` / `Close()` |
| `BasePooledObjectFactory[T]` (abstract `create`, `wrap`) | `pool.PooledObjectFactory[T]` interface: `Create() T`, `Wrap(T) *PooledObject[T]`; the outer struct implements both |
| `new DefaultPooledObject(arg)` | `pool.NewDefaultPooledObject(arg) *PooledObject[T]`; `GetObject() T` |
| `PoolUtils.synchronizedPooledFactory(f)` | `pool.SynchronizedPooledFactory(f) PooledObjectFactory[T]` (serialises `Create` and `Wrap` with a mutex) |

## Stand-in behaviour (deliberate, documented)

* The pool tracks raw objects, not `PooledObject` wrappers. `Wrap` exists on the factory interface for fidelity but the pool never calls it.
* `BorrowObject` takes an idle object if there is one; otherwise it creates one while `total < maxTotal`; otherwise it waits (`blockWhenExhausted`) or panics `Pool exhausted`. Creation runs outside the pool lock and is counted in `total` only while it runs. A failing `Create` releases its slot.
* `ReturnObject` puts the object back on the idle list if there is room under `maxIdle`; otherwise the object is dropped and counted as destroyed (no destroy callback; the default `BasePooledObjectFactory.destroyObject` is a no-op).
* `AddObjects(n)` creates up to `n` objects while under `maxTotal` and returns each to the idle list.
* After `Close`, `BorrowObject` panics `Pool not open`, and returned objects are dropped.
* `ReturnObject` does not check that the object was borrowed (Java throws `IllegalStateException`); this is an unverified simplification.
* Open question, not verified here: `VerificationPoolManager` calls `addObjects` on a field typed `ObjectPool[Worker]`. I have not confirmed that commons-pool2's `ObjectPool` interface declares `addObjects`; the Go interface includes it so the translated call type-checks.
