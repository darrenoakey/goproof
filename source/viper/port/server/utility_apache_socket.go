/**
 * Licensed to the Apache Software Foundation (ASF) under one or more
 * contributor license agreements.  See the NOTICE file distributed with
 * this work for additional information regarding copyright ownership.
 * The ASF licenses this file to You under the Apache License, Version 2.0
 * (the "License"); you may not use this file except in compliance with
 * the License.  You may obtain a copy of the License at
 *
 *      http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

// Source: ViperServer src/main/scala/viper/server/utility/apache/Socket.scala

package server

import (
	"net"
	"strconv"

	"gobra-direct/viper/rt"
)

type SocketT struct{ _ byte }
var Socket=&SocketT{}

// The minimum server currentMinPort number. Set at 1100 to avoid returning privileged
// currentMinPort numbers.
//
// Source: http://svn.apache.org/viewvc/camel/trunk/components/camel-test/src/main/java/org/apache/camel/test/AvailablePortFinder.java?view=markup#l39
func (*SocketT) MIN_PORT_NUMBER() int{return 1100}
// The maximum server currentMinPort number.
func (*SocketT) MAX_PORT_NUMBER() int{return 65535}

// Checks to see if a specific port is available.
//
// Source: http://svn.apache.org/viewvc/camel/trunk/components/camel-test/src/main/java/org/apache/camel/test/AvailablePortFinder.java
// Source: https://stackoverflow.com/questions/434718/sockets-discover-port-availability-using-java
//
// @param port the port to check for availability
func (s *SocketT) Available(port int) bool {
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
