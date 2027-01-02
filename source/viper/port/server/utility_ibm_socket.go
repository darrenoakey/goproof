/*******************************************************************************
 * Copyright (c) 2000, 2015 IBM Corporation and others.
 *
 * This program and the accompanying materials
 * are made available under the terms of the Eclipse Public License 2.0
 * which accompanies this distribution, and is available at
 * https://www.eclipse.org/legal/epl-2.0/
 *
 * SPDX-License-Identifier: EPL-2.0
 *
 * Contributors:
 *     IBM Corporation - initial API and implementation
 *******************************************************************************/

// Source: ViperServer src/main/scala/viper/server/utility/ibm/Socket.scala

package server

import (
 "context"
	"net"
	"strconv"
 "syscall"

	"gobra-direct/viper/rt"
)

type SocketObjT struct{ _ byte }
var SocketObj=&SocketObjT{}

// The minimum server currentMinPort number. Set at 1100 to avoid returning privileged
// currentMinPort numbers.
//
// Source: http://svn.apache.org/viewvc/camel/trunk/components/camel-test/src/main/java/org/apache/camel/test/AvailablePortFinder.java?view=markup#l39
func (*SocketObjT) MIN_PORT_NUMBER() int{return 1100}
// The maximum server currentMinPort number.
func (*SocketObjT) MAX_PORT_NUMBER() int{return 65535}

// Returns a free port number on localhost.
//
// Heavily inspired from org.eclipse.jdt.launching.SocketUtil (to avoid a dependency to JDT just because of this).
// Slightly improved with close() missing in JDT. And throws exception instead of returning -1.
//
// Source: https://gist.github.com/vorburger/3429822
// TODO: check license
//
// @return a free port number on localhost
// @throws java.lang.IllegalStateException if unable to find a free port
func (*SocketObjT) FindFreePort() int {
	socket,err:=net.ListenTCP("tcp",&net.TCPAddr{Port:0})
	if err!=nil {panic(rt.NewIllegalStateException("Could not find a free TCP/IP port to start ViperServer on"))}
	defer socket.Close()
 if err:=viperSocketReuseAddress(socket);err!=nil{panic(rt.NewIllegalStateException("Could not find a free TCP/IP port to start ViperServer on"))}
	port:=socket.Addr().(*net.TCPAddr).Port
	socket.Close() // Ignore IOException on close()
	return port
}

// Checks to see if a specific port is available.
//
// Source: http://svn.apache.org/viewvc/camel/trunk/components/camel-test/src/main/java/org/apache/camel/test/AvailablePortFinder.java
// Source: https://stackoverflow.com/questions/434718/sockets-discover-port-availability-using-java
//
// @param port the port to check for availability
func (s *SocketObjT) Available(port int) bool {
	if port<s.MIN_PORT_NUMBER() || port>s.MAX_PORT_NUMBER(){
		panic(rt.NewIllegalArgumentException("Invalid start port: "+strconv.Itoa(port)))
	}
	ss,err:=net.ListenTCP("tcp",&net.TCPAddr{Port:port})
	if err!=nil{return false}
	defer ss.Close() /* should not be thrown */
 if err:=viperSocketReuseAddress(ss);err!=nil{return false}
	ds,err:=viperOpenDatagramSocket(port)
	if err!=nil{return false}
	defer ds.Close()
 if err:=viperSocketReuseAddress(ds);err!=nil{return false}
	return true
}


// Direct native equivalent of setReuseAddress(true), expressly after binding
// as in the original IBM and Apache helpers.
func viperSocketReuseAddress(socket syscall.Conn)error{
 conn,err:=socket.SyscallConn()
 if err!=nil{return err}
 var optionError error
 if err=conn.Control(func(fd uintptr){
  optionError=syscall.SetsockoptInt(int(fd),syscall.SOL_SOCKET,syscall.SO_REUSEADDR,1)
 });err!=nil{return err}
 return optionError
}


// java.net.DatagramSocket starts with SO_REUSEADDR disabled. Its
// callers above enable it only after bind, as does the upstream source.
// The matching ServerSocket pre-bind setting, unlike this, is platform-defined.
func viperOpenDatagramSocket(port int)(*net.UDPConn,error){
 config:=net.ListenConfig{Control:func(_, _ string,socket syscall.RawConn)error{
  var optionError error
  if err:=socket.Control(func(fd uintptr){
   optionError=syscall.SetsockoptInt(int(fd),syscall.SOL_SOCKET,syscall.SO_REUSEADDR,0)
  });err!=nil{return err}
  return optionError
 }}
 socket,err:=config.ListenPacket(context.Background(),"udp",net.JoinHostPort("",strconv.Itoa(port)))
 if err!=nil{return nil,err}
 return socket.(*net.UDPConn),nil
}
