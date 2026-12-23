package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"time"
)

// How a run of the verifier ended.
const (
	endedExit   = "exit"
	endedSignal = "signal"
	endedTime   = "time"
	endedMemory = "memory"
)

// observation is what one run did, before any comparison.
type observation struct {
	SHA256  string          `json:"sha256"` // of the file, read before the run
	Ended   string          `json:"ended"`
	Exit    int             `json:"exit"` // the signal's number when ended by one
	Report  json.RawMessage `json:"report,omitempty"`
	Stderr  string          `json:"stderr,omitempty"`
	Seconds float64         `json:"seconds"`
	PeakMiB int64           `json:"peak_mib"` // largest sample; 0 if none was taken
}

type bounds struct {
	Solve  time.Duration
	Wall   time.Duration
	Memory int64 // bytes of resident memory
	Sample time.Duration
}

const (
	maxStderr       = 1 << 20
	maxReport       = 32 << 20
	maxFailedSample = 5
)

// boundedBuffer keeps the first bytes and swallows the rest.
type boundedBuffer struct {
	b     bytes.Buffer
	limit int
}

func (w *boundedBuffer) Write(p []byte) (int, error) {
	if room := w.limit - w.b.Len(); room > 0 {
		w.b.Write(p[:min(room, len(p))])
	}
	return len(p), nil
}

// observe runs the verifier on one file, in a process group of its own, which
// is killed when the run goes over a bound. The memory bound is sampled: a run
// can exceed it for up to one sampling interval.
func observe(ctx context.Context, verifier, file, scratch string, b bounds) (observation, error) {
	var o observation
	src, err := os.ReadFile(file)
	if err != nil {
		return o, err
	}
	o.SHA256 = sha256Hex(src)
	dir, err := os.MkdirTemp(scratch, "run-")
	if err != nil {
		return o, err
	}
	defer func() { _ = os.RemoveAll(dir) }()
	report := filepath.Join(dir, "report.json")
	cmd := exec.Command(verifier, "package", "-solve-timeout", b.Solve.String(), "-report", report, file)
	cmd.Dir, cmd.Env = dir, []string{"PATH=", "TMPDIR=" + dir, "HOME=" + dir}
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	cmd.WaitDelay = time.Second
	stderr := &boundedBuffer{limit: maxStderr}
	cmd.Stderr = stderr // standard output is the report again, as text
	began := time.Now()
	if err := cmd.Start(); err != nil {
		return o, err
	}
	var once sync.Once
	ended := ""
	kill := func(why string) {
		once.Do(func() {
			ended = why
			_ = syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL)
		})
	}
	done, watched := make(chan struct{}), make(chan struct{})
	go func() {
		defer close(watched)
		wall := time.NewTimer(b.Wall)
		defer wall.Stop()
		tick := time.NewTicker(b.Sample)
		defer tick.Stop()
		for failed := 0; ; {
			select {
			case <-done:
				return
			case <-ctx.Done():
				kill("interrupted")
				return
			case <-wall.C:
				kill(endedTime)
				return
			case <-tick.C:
				rss, err := residentBytes(cmd.Process.Pid)
				if err != nil {
					// The process may just have ended. If memory cannot be
					// measured, the bound does not hold and the run stops.
					if failed++; failed >= maxFailedSample {
						kill(endedMemory)
						return
					}
					continue
				}
				failed = 0
				o.PeakMiB = max(o.PeakMiB, rss>>20)
				if rss > b.Memory {
					kill(endedMemory)
					return
				}
			}
		}
	}()
	err = cmd.Wait()
	close(done)
	<-watched
	o.Seconds = time.Since(began).Seconds()
	if ctx.Err() != nil {
		return o, ctx.Err()
	}
	var exit *exec.ExitError
	if err != nil && !errors.As(err, &exit) && !errors.Is(err, exec.ErrWaitDelay) {
		return o, err
	}
	status, ok := cmd.ProcessState.Sys().(syscall.WaitStatus)
	switch {
	case ok && status.Signaled() && ended != "":
		o.Ended = ended
	case ok && status.Signaled():
		o.Ended, o.Exit = endedSignal, int(status.Signal())
	default: // it ended by itself, even if a kill was under way
		o.Ended, o.Exit = endedExit, cmd.ProcessState.ExitCode()
	}
	o.Stderr = excerpt(stderr.b.Bytes())
	if info, err := os.Lstat(report); err == nil && info.Mode().IsRegular() && info.Size() <= maxReport {
		if data, err := os.ReadFile(report); err == nil && json.Valid(data) {
			o.Report = data
		}
	}
	return o, nil
}

// excerpt keeps 4000 bytes: from the crash message on if there is one, which
// may follow other output.
func excerpt(b []byte) string {
	if at := goCrashRE.FindIndex(b); at != nil {
		b = b[at[0]:]
	}
	return strings.ToValidUTF8(string(b[:min(len(b), 4000)]), "?")
}

// residentBytes asks ps, which reports KiB on macOS and Linux.
func residentBytes(pid int) (int64, error) {
	out, err := exec.Command("/bin/ps", "-o", "rss=", "-p", strconv.Itoa(pid)).Output()
	if err != nil {
		return 0, err
	}
	kib, err := strconv.ParseInt(strings.TrimSpace(string(out)), 10, 64)
	return kib << 10, err
}
