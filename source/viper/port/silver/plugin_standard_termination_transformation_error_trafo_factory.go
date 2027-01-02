// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/termination/transformation/ErrorTrafoFactory.scala

package silver

// AbstractReasonTrafoFactory creates error/reason transformations.
type AbstractReasonTrafoFactory interface {
	GenerateTerminationConditionFalse(offendingNode ErrorNode) *ReTrafo
	GenerateTupleConditionFalse(offendingNode ErrorNode) *ReTrafo
	GenerateTupleSimpleFalse(offendingNode ErrorNode) *ReTrafo
	GenerateTupleDecreasesFalse(offendingNode ErrorNode) *ReTrafo
	GenerateTupleBoundedFalse(offendingNode ErrorNode) *ReTrafo
}

type ReasonTrafoFactory struct {
	offendingNode ErrorNode
 sourceFactory *sourceReasonFactoryOwner
}

func NewReasonTrafoFactory(offendingNode ErrorNode) *ReasonTrafoFactory {
	return &ReasonTrafoFactory{offendingNode: offendingNode}
}
func (x *ReasonTrafoFactory) OffendingNode() ErrorNode { return x.offendingNode }
func (*ReasonTrafoFactory) ProductPrefix() string { return "ReasonTrafoFactory" }
func (x *ReasonTrafoFactory) ProductElements() []any { return []any{x.offendingNode} }

func (x *ReasonTrafoFactory) GenerateTerminationConditionFalse(offendingNode ErrorNode) *ReTrafo {
 if x.sourceFactory!=nil{v,k:=sourceReasonFactoryGenerate(x,offendingNode,1);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason PF factory"})};return v}
	return NewReTrafo(func(reason ErrorReason) (ErrorReason, bool) {
		if matched, ok := reason.(*AssertionFalse); ok && matched != nil {
			return NewTerminationConditionFalse(offendingNode), true
		}
		return nil, false
	})
}

// GenerateTerminationConditionFalseDefault supplies the case class's default offendingNode.
func (x *ReasonTrafoFactory) GenerateTerminationConditionFalseDefault() *ReTrafo {
	return x.GenerateTerminationConditionFalse(x.offendingNode)
}

func (x *ReasonTrafoFactory) GenerateTupleConditionFalse(offendingNode ErrorNode) *ReTrafo {
 if x.sourceFactory!=nil{v,k:=sourceReasonFactoryGenerate(x,offendingNode,2);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason PF factory"})};return v}
	return NewReTrafo(func(reason ErrorReason) (ErrorReason, bool) {
		if matched, ok := reason.(*AssertionFalse); ok && matched != nil {
			return NewTupleConditionFalse(offendingNode), true
		}
		return nil, false
	})
}

// GenerateTupleConditionFalseDefault supplies the case class's default offendingNode.
func (x *ReasonTrafoFactory) GenerateTupleConditionFalseDefault() *ReTrafo {
	return x.GenerateTupleConditionFalse(x.offendingNode)
}

func (x *ReasonTrafoFactory) GenerateTupleSimpleFalse(offendingNode ErrorNode) *ReTrafo {
 if x.sourceFactory!=nil{v,k:=sourceReasonFactoryGenerate(x,offendingNode,3);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason PF factory"})};return v}
	return NewReTrafo(func(reason ErrorReason) (ErrorReason, bool) {
		if matched, ok := reason.(*AssertionFalse); ok && matched != nil {
			return NewTupleSimpleFalse(offendingNode), true
		}
		return nil, false
	})
}

// GenerateTupleSimpleFalseDefault supplies the case class's default offendingNode.
func (x *ReasonTrafoFactory) GenerateTupleSimpleFalseDefault() *ReTrafo {
	return x.GenerateTupleSimpleFalse(x.offendingNode)
}

func (x *ReasonTrafoFactory) GenerateTupleDecreasesFalse(offendingNode ErrorNode) *ReTrafo {
 if x.sourceFactory!=nil{v,k:=sourceReasonFactoryGenerate(x,offendingNode,4);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason PF factory"})};return v}
	return NewReTrafo(func(reason ErrorReason) (ErrorReason, bool) {
		if matched, ok := reason.(*AssertionFalse); ok && matched != nil {
			return NewTupleDecreasesFalse(offendingNode), true
		}
		return nil, false
	})
}

// GenerateTupleDecreasesFalseDefault supplies the case class's default offendingNode.
func (x *ReasonTrafoFactory) GenerateTupleDecreasesFalseDefault() *ReTrafo {
	return x.GenerateTupleDecreasesFalse(x.offendingNode)
}

func (x *ReasonTrafoFactory) GenerateTupleBoundedFalse(offendingNode ErrorNode) *ReTrafo {
 if x.sourceFactory!=nil{v,k:=sourceReasonFactoryGenerate(x,offendingNode,5);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination reason PF factory"})};return v}
	return NewReTrafo(func(reason ErrorReason) (ErrorReason, bool) {
		if matched, ok := reason.(*AssertionFalse); ok && matched != nil {
			return NewTupleBoundedFalse(offendingNode), true
		}
		return nil, false
	})
}

// GenerateTupleBoundedFalseDefault supplies the case class's default offendingNode.
func (x *ReasonTrafoFactory) GenerateTupleBoundedFalseDefault() *ReTrafo {
	return x.GenerateTupleBoundedFalse(x.offendingNode)
}
