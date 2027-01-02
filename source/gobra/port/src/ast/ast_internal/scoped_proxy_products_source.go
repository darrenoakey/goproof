// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// Program.scala:1669-1701. Dormant typed source proxy products for the
// actual immutable Set/Map and ordered factory boundaries; no active
// ordinary Proxy.Compare or lookup-table behavior is changed.
package internal

import (
	"unicode/utf16"
	"unicode/utf8"

	"gobra-direct/util"
)

// All nine concrete source classes. Only the first constructor parameter
// list belongs to case-class equality/hash; the second Info is excluded.
// The presence of a uniqueName field does not imply MemberProxy: in
// particular GlobalVarProxy extends ordinary Proxy.
type scopedSourceProxyValue struct {
	tag    string
	fields [2]string
	arity  int
	member bool
}

func scopedSourceProxyProduct(proxy Proxy) (scopedSourceProxyValue, bool) {
	switch x := proxy.(type) {
	case *FunctionProxy:
		if x != nil {
			return scopedSourceProxyValue{"FunctionProxy", [2]string{x.Name}, 1, false}, true
		}
	case *MethodProxy:
		if x != nil {
			return scopedSourceProxyValue{"MethodProxy", [2]string{x.Name, x.UniqueName}, 2, true}, true
		}
	case *DomainFuncProxy:
		if x != nil {
			return scopedSourceProxyValue{"DomainFuncProxy", [2]string{x.Name, x.DomainName}, 2, false}, true
		}
	case *AdtClauseProxy:
		if x != nil {
			return scopedSourceProxyValue{"AdtClauseProxy", [2]string{x.Name, x.AdtName}, 2, false}, true
		}
	case *FunctionLitProxy:
		if x != nil {
			return scopedSourceProxyValue{"FunctionLitProxy", [2]string{x.Name}, 1, false}, true
		}
	case *FPredicateProxy:
		if x != nil {
			return scopedSourceProxyValue{"FPredicateProxy", [2]string{x.Name}, 1, false}, true
		}
	case *MPredicateProxy:
		if x != nil {
			return scopedSourceProxyValue{"MPredicateProxy", [2]string{x.Name, x.UniqueName}, 2, true}, true
		}
	case *LabelProxy:
		if x != nil {
			return scopedSourceProxyValue{"LabelProxy", [2]string{x.Name}, 1, false}, true
		}
	case *GlobalVarProxy:
		if x != nil {
			return scopedSourceProxyValue{"GlobalVarProxy", [2]string{x.Name, x.UniqueName}, 2, false}, true
		}
	}
	return scopedSourceProxyValue{}, false
}

// Source case-class ==: admitted concrete class, source self-reflexivity,
// then first constructor list String equality in declaration order. No
// metadata, pretty representation, or compare==0 substitutes for equality.
// Invalid native UTF8 is not evidence of a JVM string. Short-circuit just
// as the source-generated equals does; no unrelated field is demanded.
func ScopedSourceInternalProxyEqual(a, b Proxy) (bool, bool) {
	left, lk := scopedSourceProxyProduct(a)
	right, rk := scopedSourceProxyProduct(b)
	if !lk || !rk {
		return false, false
	}
	if a == b {
		return true, true
	}
	if left.tag != right.tag {
		return false, true
	}
	for i := 0; i < left.arity; i++ {
		l, r := left.fields[i], right.fields[i]
		if !utf8.ValidString(l) || !utf8.ValidString(r) {
			return false, false
		}
		if l != r {
			return false, true
		}
	}
	return true, true
}

// Source AnyRef.eq only for the actual retained concrete pointer objects;
// the equality of names or constructor products cannot establish identity.
func ScopedSourceInternalProxySame(a, b Proxy) (bool, bool) {
	if _, ok := scopedSourceProxyProduct(a); !ok {
		return false, false
	}
	if _, ok := scopedSourceProxyProduct(b); !ok {
		return false, false
	}
	return a == b, true
}

// Source case-class ##, including the class product prefix and each first
// list String. Use the independently reviewed Scala 2.13.18 product and
// Java String hash laws, with refusal for any unsupported string.
func ScopedSourceInternalProxyHash(proxy Proxy) (uint32, bool) {
	product, ok := scopedSourceProxyProduct(proxy)
	if !ok {
		return 0, false
	}
	var fields [2]uint32
	for i := 0; i < product.arity; i++ {
		h, known := util.ScalaUTF16StringHash(product.fields[i])
		if !known {
			return 0, false
		}
		fields[i] = h
	}
	return util.ScalaCaseClassValueHash(product.tag, fields[:product.arity]...)
}

// Source Proxy.compare's name.compare(that.name), overridden by
// MemberProxy only when the other operand is also a MemberProxy.
// MethodProxy and MPredicateProxy compare their uniqueName with one
// another even across these concrete classes. All other combinations
// compare their name, including GlobalVarProxy's ordinary Proxy override.
// Return the exact signed Java String.compareTo difference, not the
// normalized sign of the current ordinary compareStrings helper.
func ScopedSourceInternalProxyCompare(a, b Proxy) (int, bool) {
	left, lk := scopedSourceProxyProduct(a)
	right, rk := scopedSourceProxyProduct(b)
	if !lk || !rk {
		return 0, false
	}
	i := 0
	if left.member && right.member {
		i = 1
	}
	l, r := left.fields[i], right.fields[i]
	if !utf8.ValidString(l) || !utf8.ValidString(r) {
		return 0, false
	}
	x, y := utf16.Encode([]rune(l)), utf16.Encode([]rune(r))
	const maxJVMStringUnits = int64(1<<31 - 1)
	if int64(len(x)) > maxJVMStringUnits || int64(len(y)) > maxJVMStringUnits {
		return 0, false
	}
	for j := 0; j < len(x) && j < len(y); j++ {
		if x[j] != y[j] {
			return int(x[j]) - int(y[j]), true
		}
	}
	return len(x) - len(y), true
}
