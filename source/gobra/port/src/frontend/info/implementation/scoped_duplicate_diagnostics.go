// Exact source message construction; order comes from pinned AdvancedMemberSet
// construction provenance rather than Go's unordered duplicate-name set.
package implementation

import (
	"fmt"
	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/sourcebase"
)

type scopedDuplicateKeys interface { PinnedSmallDuplicateKeys() ([]string,bool) }
func scopedDuplicateErrors(set scopedDuplicateKeys,n ast.PType,remaining func(scopedDuplicateKeys) []string) []sourcebase.Message {
	keys,ok:=set.PinnedSmallDuplicateKeys()
	if !ok { keys=remaining(set) }
	return scopedDuplicateMessages(n,keys)
}
func scopedDuplicateMessages(n ast.PType,keys []string) []sourcebase.Message {
	var out []sourcebase.Message
	for _,key:=range keys { out=append(out,sourcebase.ErrorMessage(n,fmt.Sprintf("type %s has member %s more than once",n,key),true)...) }
	return out
}
