package rt

// Future is a result that arrives later: the read side of java.util.concurrent.CompletableFuture and
// scala.concurrent.Future. Value blocks until Done is closed.
type Future[T any] interface {
	Done() <-chan struct{}
	Value() (T, error)
}
