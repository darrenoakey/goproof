// OpenJDK21+35 ArrayDeque.removeLastOccurrence/delete and ArrayList
// selected source operations for JGraphT ProbeIterator; GPL2 Classpath
// exception. Logical array backing only, physical/runtime held.
package silver
func(q *sourceSCCJDKDeque[A])removeLastOccurrence(o *A,equal func(*A,*A)(bool,bool))(bool,bool){
    if o==nil{return false,true};if equal==nil{return false,false}
    es:=q.elements;i,end:=q.tail,q.head;to:=0;if i>=end{to=end}
    for{
        for i--;i>to-1;i--{
            same,k:=equal(o,es[i]);if !k{return false,false};if same{q.delete(i);return true,true}
        }
        if to==end{break};i=len(es);to=end
    }
    return false,true
}
func sourceHeightDequeSub(i,j,m int)int{i-=j;if i<0{i+=m};return i}
func(q *sourceSCCJDKDeque[A])delete(i int)bool{
    es:=q.elements;capacity:=len(es);h,t:=q.head,q.tail
    front:=sourceHeightDequeSub(i,h,capacity);back:=sourceHeightDequeSub(t,i,capacity)-1
    if front<back{
        if h<=i{copy(es[h+1:h+1+front],es[h:h+front])}else{
            copy(es[1:i+1],es[0:i]);es[0]=es[capacity-1]
            n:=front-(i+1);copy(es[h+1:h+1+n],es[h:h+n])
        }
        es[h]=nil;q.head=sourceSCCJDKInc(h,capacity);return false
    }
    q.tail=sourceSCCJDKDec(t,capacity)
    if i<=q.tail{copy(es[i:i+back],es[i+1:i+1+back])}else{
        n:=capacity-(i+1);copy(es[i:i+n],es[i+1:i+1+n])
        es[capacity-1]=es[0];copy(es[0:t-1],es[1:t])
    }
    es[q.tail]=nil;return true
}
type sourceHeightProbePath struct{
    data []*sourceHeightSCCWrapper
    size,modCount int32
    // Original ArrayList() default empty backing vs first allocation.
    defaultEmpty bool
}
func sourceNewHeightProbePath()*sourceHeightProbePath{return &sourceHeightProbePath{defaultEmpty:true}}
func(p *sourceHeightProbePath)add(v *sourceHeightSCCWrapper)bool{
    p.modCount++;s:=int(p.size);es:=p.data
    if s==len(es){
        old:=len(es);length:=old+(old>>1);if length<s+1{length=s+1};if p.defaultEmpty&&length<10{length=10}
        if length>1<<26{return false};n:=make([]*sourceHeightSCCWrapper,length);copy(n,es);p.data=n;es=n;p.defaultEmpty=false
    }
    es[s]=v;p.size++;return true
}
func(p *sourceHeightProbePath)at(i int32)(*sourceHeightSCCWrapper,bool){if i<0||i>=p.size{return nil,false};return p.data[i],true}
func(p *sourceHeightProbePath)remove(i int32)bool{
    if i<0||i>=p.size{return false}
    // Original ArrayList.fastRemove increments modCount, shift backing
    // suffix if necessary, null old last and record new size.
    p.modCount++;n:=p.size-1
    if n>i{copy(p.data[i:n],p.data[i+1:p.size])}
    p.size=n;p.data[n]=nil;return true
}
func(p *sourceHeightProbePath)indexOf(v *sourceHeightSCCWrapper)(int32,bool){
    if !sourceHeightSCCWrapperKnown(v){return -1,false}
    for i:=int32(0);i<p.size;i++{eq,k:=sourceHeightSCCWrapperEqual(v,p.data[i]);if !k{return -1,false};if eq{return i,true}}
    return -1,true
}
