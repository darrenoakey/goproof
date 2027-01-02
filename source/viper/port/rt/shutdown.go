package rt

import (
	"io"
	"os"
	"os/signal"
	"sync"
	"syscall"
)

// ShutdownHook is a java.lang.Thread registered with Runtime.addShutdownHook.
type ShutdownHook struct{ run func() }

// NewShutdownHook is new Thread { override def run() = ... }.
func NewShutdownHook(run func()) *ShutdownHook { return &ShutdownHook{run} }

var shutdown struct {
	mu      sync.Mutex
	hooks   map[*ShutdownHook]struct{}
	watched bool
	started bool
}

// AddShutdownHook is Runtime.getRuntime.addShutdownHook. The hooks run when the program calls Exit and, as in the
// JVM, when it receives SIGHUP, SIGINT or SIGTERM. They do not run when the process is killed or calls os.Exit.
// A program has to start its main method with Main, because Go gives no notice when main returns.
func AddShutdownHook(h *ShutdownHook) {
	shutdown.mu.Lock()
	defer shutdown.mu.Unlock()
	if shutdown.started {
		panic(NewIllegalStateException("Shutdown in progress"))
	}
	if _, ok := shutdown.hooks[h]; ok {
		panic(NewIllegalArgumentException("Hook previously registered"))
	}
	if shutdown.hooks == nil {
		shutdown.hooks = map[*ShutdownHook]struct{}{}
	}
	shutdown.hooks[h] = struct{}{}
	if !shutdown.watched {
		shutdown.watched = true
		watchTerminationSignals()
	}
}

// RemoveShutdownHook is Runtime.getRuntime.removeShutdownHook. It tells whether the hook was registered.
func RemoveShutdownHook(h *ShutdownHook) bool {
	shutdown.mu.Lock()
	defer shutdown.mu.Unlock()
	if shutdown.started {
		panic(NewIllegalStateException("Shutdown in progress"))
	}
	_, ok := shutdown.hooks[h]
	delete(shutdown.hooks, h)
	return ok
}

// watchTerminationSignals handles the signals on which the JVM shuts down. An ignored signal, as under nohup, stays
// ignored.
func watchTerminationSignals() {
	var watched []os.Signal
	for _, s := range []os.Signal{syscall.SIGHUP, syscall.SIGINT, syscall.SIGTERM} {
		if !signal.Ignored(s) {
			watched = append(watched, s)
		}
	}
	if len(watched) == 0 {
		return
	}
	c := make(chan os.Signal, 1)
	signal.Notify(c, watched...)
	go func() { Exit(128 + int((<-c).(syscall.Signal))) }()
}

// Exit is System.exit (scala.sys.exit): it runs all shutdown hooks concurrently, waits for them and ends the process.
// A second call, also one made by a hook, blocks until the process ends. It never returns.
func Exit(status int) {
	shutdown.mu.Lock()
	if shutdown.started {
		shutdown.mu.Unlock()
		select {}
	}
	shutdown.started = true
	hooks := shutdown.hooks
	shutdown.hooks = nil
	shutdown.mu.Unlock()

	var running sync.WaitGroup
	for h := range hooks {
		running.Add(1)
		go func() {
			defer running.Done()
			defer func() { // the uncaught exception handler of a hook thread
				if r := recover(); r != nil {
					PrintStackTrace(os.Stderr, AsError(r))
				}
			}()
			h.run()
		}()
	}
	running.Wait()
	os.Exit(status)
}

// Main runs body as the java launcher runs a static main method: an uncaught exception is printed to standard error and
// makes the exit status 1, otherwise the status is 0. The shutdown hooks run in both cases. It never returns.
func Main(body func()) {
	defer func() {
		if r := recover(); r != nil {
			_, _ = io.WriteString(os.Stderr, "Exception in thread \"main\" ")
			PrintStackTrace(os.Stderr, AsError(r))
			Exit(1)
		}
	}()
	body()
	Exit(0)
}
