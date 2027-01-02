// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/predicateinstance/PredicateInstanceErrors.scala

package silver

type PredicateInstanceError interface {
	ExtensionAbstractVerificationError
	Is_PredicateInstanceError()
}

type PredicateInstanceErrorBase struct {
	AbstractVerificationErrorBase
}

func (*PredicateInstanceErrorBase) Is_ExtensionAbstractVerificationError() {}
func (*PredicateInstanceErrorBase) Is_PredicateInstanceError() {}
func (*PredicateInstanceErrorBase) Is_ErrorMessage() {}
func (x *PredicateInstanceErrorBase) IsExpected() bool { return errorMessageIsExpected(x.Self().(ErrorMessage)) }

type PredicateInstanceNoAccess struct {
 sourceNoAccess *sourcePredicateInstanceNoAccessOwner
	PredicateInstanceErrorBase
	offendingNode ErrorNode
	reason ErrorReason
	cached bool
}

func NewPredicateInstanceNoAccess(offendingNode ErrorNode, reason ErrorReason, cached bool) *PredicateInstanceNoAccess {
	x := &PredicateInstanceNoAccess{offendingNode: offendingNode, reason: reason, cached: cached}
	x.InitSelf(x)
	return x
}

func (x *PredicateInstanceNoAccess) OffendingNode() ErrorNode { return x.offendingNode }
func (x *PredicateInstanceNoAccess) Reason() ErrorReason { return x.reason }
func (x *PredicateInstanceNoAccess) Cached() bool { return x.cached }
func (*PredicateInstanceNoAccess) Text() string { return "Accessing predicate instance might fail." }
func (x *PredicateInstanceNoAccess) WithReason(reason ErrorReason) AbstractVerificationError {
 if x.sourceNoAccess!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source PredicateInstanceNoAccess native copy held"})}
	return NewPredicateInstanceNoAccess(x.offendingNode, x.reason, x.cached)
}
func (*PredicateInstanceNoAccess) Id() string { return "predicateinstance.no.access" }
func (x *PredicateInstanceNoAccess) WithNode(offendingNode ErrorNode) ErrorMessage {
 if x.sourceNoAccess!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source PredicateInstanceNoAccess native copy held"})}
	return NewPredicateInstanceNoAccess(offendingNode, x.reason, x.cached)
}
func (*PredicateInstanceNoAccess) ProductPrefix() string { return "PredicateInstanceNoAccess" }
func (x *PredicateInstanceNoAccess) ProductElements() []any { return []any{x.offendingNode, x.reason, x.cached} }
