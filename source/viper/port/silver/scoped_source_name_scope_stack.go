// Source: Scala 2.13.18 mutable.Stack / ArrayDeque.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
package silver
import "gobra-direct/viper/rt"
// Selected Resolver.scala998/1026/1048 nullable PScope stack.
// Stack() -> new Stack(initialSize16) -> ArrayDeque.alloc(16)
// yields 32 slots (one unused); push prepends, pop removes head,
// no shrink in original pop default.
type sourceNameScopeStack struct{
    self *sourceNameScopeStack
    data []PScope
    start,end int
}
func sourceNewNameScopeStack()*sourceNameScopeStack{
    x:=&sourceNameScopeStack{data:make([]PScope,32)};x.self=x;return x
}
func(x *sourceNameScopeStack)known()bool{
    return x!=nil&&x.self==x&&len(x.data)>=32&&(len(x.data)&(len(x.data)-1))==0&&x.start>=0&&x.start<len(x.data)&&x.end>=0&&x.end<len(x.data)
}
func(x *sourceNameScopeStack)length()int{return (x.end-x.start)&(len(x.data)-1)}
func(x *sourceNameScopeStack)push(scope PScope)bool{
    if !x.known(){return false}
    if scope!=nil&&!sourcePNodeOwned(scope){return false}
    // Actual ensureSize(length+1), normal mustGrow branch.
    n:=x.length()
    if n+1>=len(x.data){
        if len(x.data)>=1<<29{return false}
        resized:=make([]PScope,len(x.data)*2)
        for i:=0;i<n;i++{resized[i]=x.data[(x.start+i)&(len(x.data)-1)]}
        x.data=resized;x.start=0;x.end=n
    }
    x.start=(x.start-1)&(len(x.data)-1)
    x.data[x.start]=scope
    return true
}
func(x *sourceNameScopeStack)pop()(PScope,bool){
    if !x.known(){return nil,false}
    if x.start==x.end{panic(rt.NewNoSuchElementException("empty collection"))}
    result:=x.data[x.start]
    x.data[x.start]=nil
    x.start=(x.start+1)&(len(x.data)-1)
    return result,true
}
