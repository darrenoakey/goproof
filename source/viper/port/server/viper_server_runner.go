// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/ViperServerRunner.scala

package server

import (
	"errors"
	"fmt"
	"net"
	"strings"
	"sync/atomic"
	"syscall"

	"gobra-direct/viper/deps/lsp4j"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/server/core"
)

type ViperServerRunnerT struct{ viperServerHttp *ViperHttpServer }

var ViperServerRunner = &ViperServerRunnerT{}

func (r *ViperServerRunnerT) ViperServerHttp() *ViperHttpServer { return r.viperServerHttp }
func (r *ViperServerRunnerT) SetViperServerHttp(v *ViperHttpServer) { r.viperServerHttp = v }

func (r *ViperServerRunnerT) Main(args []string) {
	fmt.Printf("%s %s\n", BuildInfo.ProjectName(), BuildInfo.ProjectVersionExtended())
	config := NewViperConfig(args)
	executor := core.NewDefaultVerificationExecutionContext("Actor_System", "thread", rt.Some(config.NThreads().Apply()))
	if config.ServerMode().Apply() == config.SERVER_MODE_LSP() {
		r.runLspServer(config, executor)
	} else if config.ServerMode().Apply() == config.SERVER_MODE_HTTP() {
		r.RunHttpServer(config, executor)
	} else {
		panic(rt.NewRuntimeException(fmt.Sprintf("unknown server mode %s", config.ServerMode().Apply())))
	}
}

// RunHttpServer runs VCS in HTTP mode.
func (r *ViperServerRunnerT) RunHttpServer(config *ViperConfig, executor VerificationExecutionContext) {
	r.viperServerHttp = NewViperHttpServer(config, executor)
	r.viperServerHttp.Start2()
	// wait until server has been stopped:
	<-r.viperServerHttp.Stopped().Done()
	fmt.Println("HTTP server has been stopped")
	executor.Terminate(1000)
	fmt.Println("executor service has been shut down")
	// the following `exit` call is required such that the server eventually terminates for `longDuration.vpr` in the
	// test suite of viper-ide
	rt.Exit(0)
}

// runLspServer runs VCS in LSP mode.
func (r *ViperServerRunnerT) runLspServer(config *ViperConfig, executor VerificationExecutionContext) {
	rt.TryCatch(func() struct{} {
		done := unitFutureFlatMap(executor.Execute, r.startServer(config, executor), func(started rt.Tuple2[*ServerSocket, *ViperServerService]) UnitFuture {
			serverSocket, server := started.F1, started.F2
			url := serverSocket.GetHostAddress()
			port := serverSocket.GetLocalPort()
			serverUrl := fmt.Sprintf("%s:%d", url, port)
			r.announcePort(port)
			fmt.Printf("going to listen on port %d for LSP\n", port)
			return r.processRequests(config, serverSocket, server, serverUrl, executor)
		})

		// wait until server is done:
		if failure := done.Failure(); failure != nil {
			panic(failure)
		}
		fmt.Println("all clients have been processed")
		executor.Terminate(1000)
		fmt.Println("executor service has been shut down")
		rt.Exit(0)
		return struct{}{}
	}, func(e error) (struct{}, bool) {
		if !isIOException(e) {
			return struct{}{}, false
		}
		fmt.Printf("IOException occurred: %s\n", rt.Str(e))
		rt.Exit(1)
		return struct{}{}, true
	}, nil)
}

func (r *ViperServerRunnerT) startServer(config *ViperConfig, executor VerificationExecutionContext) JobFuture[rt.Tuple2[*ServerSocket, *ViperServerService]] {
	serverSocket := NewServerSocket(config.Port().Apply())
	server := NewViperServerService(config, executor)
	return unitFutureFlatMapTo(executor.Execute, server.Start2(), func() JobFuture[rt.Tuple2[*ServerSocket, *ViperServerService]] {
		return jobFutureSuccessful(rt.T2(serverSocket, server))
	})
}

func (*ViperServerRunnerT) announcePort(port int) {
	// write port number in a predefined format to standard output such that clients can parse it
	// do not change this format without adapting clients such as the Viper-IDE client
	// regex for parsing: "<ViperServerPort:(\d+)>"
	fmt.Printf("<ViperServerPort:%d>\n", port)
}

func (r *ViperServerRunnerT) processRequests(config *ViperConfig, serverSocket *ServerSocket, server *ViperServerService, serverUrl string, executor VerificationExecutionContext) UnitFuture {
	var clientFutures []UnitFuture

	for {
		socket := serverSocket.Accept()
		clientFuture := r.handleClient(config, server, socket, serverUrl, executor)
		clientFutures = append(clientFutures, clientFuture)
		if serverSocket.IsClosed() || config.SingleClientMode().Apply() {
			break
		}
	}

	return unitFutureSequence(clientFutures)
}

// handleClient processes client requests arriving on `socket`.
// The returned future completes when stream is closed.
func (r *ViperServerRunnerT) handleClient(config *ViperConfig, server *ViperServerService, socket net.Conn, serverUrl string, executor VerificationExecutionContext) UnitFuture {
	fmt.Printf("client connected: %s\n", socketString(socket))
	receiver := NewCustomReceiver(config, server, serverUrl, executor)
	launcher := r.createLauncher(receiver, socket, executor)
	receiver.Connect(launcher.GetRemoteProxy())
	// convert Java Future to Scala Future:
	return unitFutureMap(executor.Execute, unitFutureSuccessful(), func() {
		launcher.StartListening().Get()
		fmt.Printf("client disconnected: %s\n", socketString(socket))
		receiver.Disconnected()
		if err := socket.Close(); err != nil {
			panic(newSocketException("java.net.SocketException", err))
		}
	})
}

func (*ViperServerRunnerT) createLauncher(server *CustomReceiver, socket net.Conn, executor VerificationExecutionContext) lsp4j.Launcher[IdeLanguageClient] {
	// Launcher.createLauncher cannot be called as we want to pass in an executor service
	// Hence, we directly use Launcher.Builder:
	return lsp4j.NewBuilder[IdeLanguageClient]().
		SetLocalService(server).
		SetRemoteInterface(newIdeLanguageClientProxy).
		SetInput(socket).
		SetOutput(socket).
		SetExecutorService(executor.ExecutorService()).
		Create()
}

// unitFutureSequence is Future.sequence(fs).map(_ => ()): it fails as soon as one of the futures fails.
func unitFutureSequence(fs []UnitFuture) UnitFuture {
	if len(fs) == 0 {
		return unitFutureSuccessful()
	}
	result := core.NewUnitPromise()
	var pending atomic.Int64
	pending.Store(int64(len(fs)))
	for _, f := range fs {
		core.UnitFutureOnComplete(core.OnCallingThread, f, func(failure any) {
			if failure != nil {
				result.TryComplete(rt.AsError(failure))
			} else if pending.Add(-1) == 0 {
				result.TryComplete(nil)
			}
		})
	}
	return result
}

// --- java.net and java.io boundary ---

// isIOException matches java.io.IOException and its subclasses.
func isIOException(e error) bool {
	switch e.(type) {
	case *rt.IOException, *rt.FileNotFoundException, *NoSuchFileException:
		return true
	}
	return false
}

func newSocketException(name string, err error) *rt.IOException {
	return &rt.IOException{Throwable: rt.NewThrowable(name, err.Error())}
}

// ServerSocket is java.net.ServerSocket.
type ServerSocket struct {
	listener net.Listener
	closed atomic.Bool
}

// NewServerSocket listens on all interfaces; port 0 selects a free port.
func NewServerSocket(port int) *ServerSocket {
	if port < 0 || port > 65535 {
		panic(rt.NewIllegalArgumentException(fmt.Sprintf("Port value out of range: %d", port)))
	}
	listener, err := net.ListenTCP("tcp", &net.TCPAddr{Port: port})
	if err != nil {
		if errors.Is(err, syscall.EADDRINUSE) || errors.Is(err, syscall.EACCES) {
			panic(newSocketException("java.net.BindException", err))
		}
		panic(newSocketException("java.net.SocketException", err))
	}
	return &ServerSocket{listener: listener}
}
func (s *ServerSocket) Accept() net.Conn {
	socket, err := s.listener.Accept()
	if err != nil {
		panic(newSocketException("java.net.SocketException", err))
	}
	return socket
}
func (s *ServerSocket) Close() {
	s.closed.Store(true)
	if err := s.listener.Close(); err != nil {
		panic(newSocketException("java.net.SocketException", err))
	}
}
func (s *ServerSocket) IsClosed() bool { return s.closed.Load() }
func (s *ServerSocket) GetLocalPort() int { return s.listener.Addr().(*net.TCPAddr).Port }

// GetHostAddress is getInetAddress.getHostAddress.
func (s *ServerSocket) GetHostAddress() string { return hostAddress(s.listener.Addr().(*net.TCPAddr)) }

// hostAddress is InetAddress.getHostAddress. The JVM represents the wildcard address as 0.0.0.0, and it prints
// IPv6 addresses as eight groups without zero compression.
func hostAddress(address *net.TCPAddr) string {
	if len(address.IP) == 0 || address.IP.IsUnspecified() {
		return "0.0.0.0"
	}
	if ipv4 := address.IP.To4(); ipv4 != nil {
		return ipv4.String()
	}
	groups := make([]string, 0, 8)
	for i := 0; i+1 < len(address.IP); i += 2 {
		groups = append(groups, fmt.Sprintf("%x", int(address.IP[i])<<8|int(address.IP[i+1])))
	}
	host := strings.Join(groups, ":")
	if address.Zone != "" {
		host += "%" + address.Zone
	}
	return host
}

// socketString is Socket.toString.
func socketString(socket net.Conn) string {
	remote, local := socket.RemoteAddr().(*net.TCPAddr), socket.LocalAddr().(*net.TCPAddr)
	return fmt.Sprintf("Socket[addr=/%s,port=%d,localport=%d]", hostAddress(remote), remote.Port, local.Port)
}

// BuildInfoT is the object viper.viperserver.BuildInfo, which sbt generates from the buildInfoKeys in build.sbt.
type BuildInfoT struct {
	projectName string
	projectVersion string
	scalaVersion string
	sbtVersion string
	gitRevision string
	gitBranch string
}

// BuildInfo has the values of the pinned upstream checkout (a detached HEAD).
var BuildInfo = &BuildInfoT{
	projectName: "ViperServer",
	projectVersion: "3.1.0",
	scalaVersion: "2.13.18",
	sbtVersion: "1.6.2",
	gitRevision: "2fb1481",
	gitBranch: "HEAD",
}

func (b *BuildInfoT) ProjectName() string { return b.projectName }
func (b *BuildInfoT) ProjectVersion() string { return b.projectVersion }
func (b *BuildInfoT) ScalaVersion() string { return b.scalaVersion }
func (b *BuildInfoT) SbtVersion() string { return b.sbtVersion }
func (b *BuildInfoT) GitRevision() string { return b.gitRevision }
func (b *BuildInfoT) GitBranch() string { return b.gitBranch }

// ProjectVersionExtended combines version with branch name (if not 'master') and the git revision.
func (b *BuildInfoT) ProjectVersionExtended() string {
	branch := ""
	if b.gitBranch != "master" {
		branch = "@" + b.gitBranch
	}
	return fmt.Sprintf("%s (%s%s)", b.projectVersion, b.gitRevision, branch)
}
