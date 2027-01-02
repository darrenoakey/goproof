// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon-common common/src/main/scala/config/package.scala

package silicon

import (
 "gobra-direct/viper/silver"
	"regexp"
	"strconv"
	"strings"
)

// ConfigPkgT is the package object of viper.silicon.common.config.
type ConfigPkgT struct{ _ byte }

var ConfigPkg = &ConfigPkgT{}

func (*ConfigPkgT) WildcardToRegex(str string) string {
	s := strings.ReplaceAll(str, ".", "\\.")
	s = strings.ReplaceAll(s, "?", ".?")
	s = strings.ReplaceAll(s, "*", ".*?")
	return strings.ReplaceAll(s, "$", "\\$")
}

// VersionComparatorT is the object VersionComparator (java.util.Comparator[String]).
type VersionComparatorT struct{ _ byte }

var VersionComparator = &VersionComparatorT{}

// configGroupedInt matches an integer with group separators, which Java's Scanner accepts as an int token.
var configGroupedInt = regexp.MustCompile(`^[-+]?[1-9][0-9]?[0-9]?(,[0-9]{3})+$`)

// configVersionInt reports whether tok is a whole int token, as Java's Scanner.hasNextInt does.
func configVersionInt(tok string) (int64, bool) {
	if configGroupedInt.MatchString(tok) {
		tok = strings.ReplaceAll(tok, ",", "")
	}
	n, err := strconv.ParseInt(tok, 10, 32)
	return n, err == nil
}

// Compare is inspired by http://sambarrow.com/compare-version-string-in-scala-java/.
// The Java Scanner over the delimiter "\\." is emulated by splitting on "." and reading int tokens in order;
// the Scanner skips one delimiter in front of the first token.
func (*VersionComparatorT) Compare(version1, version2 string) int {
	t1 := strings.Split(strings.TrimPrefix(version1, "."), ".")
	t2 := strings.Split(strings.TrimPrefix(version2, "."), ".")
	i := 0
	for i < len(t1) && i < len(t2) {
		c1, ok1 := configVersionInt(t1[i])
		c2, ok2 := configVersionInt(t2[i])
		if !ok1 || !ok2 {
			break
		}
		if c1 > c2 {
			return 1
		} else if c1 < c2 {
			return -1
		}
		i++
	}
	if i < len(t1) {
		if _, ok := configVersionInt(t1[i]); ok {
			return 1
		}
	}
	if i < len(t2) {
		if _, ok := configVersionInt(t2[i]); ok {
			return -1
		}
	}
	return 0
}

// Version is a case class wrapping a version string.
type Version struct {
 sourceVersion *sourceVersionOwner
	version string
}

func NewVersion(version string) *Version { return &Version{version:version} }

func (v *Version) Version() string { if v.sourceVersion!=nil{v.requireSourceVersion()};return v.version }

func (v *Version) Gt(other *Version) bool {
 if sourceVersionPairMarked(v,other){return sourceVersionComparisonRequired(v,other)==1}
	return VersionComparator.Compare(v.version, other.version) == 1
}

func (v *Version) Ge(other *Version) bool {
 if sourceVersionPairMarked(v,other){return sourceVersionComparisonRequired(v,other)>=0}
	return VersionComparator.Compare(v.version, other.version) >= 0
}

func (v *Version) Lt(other *Version) bool {
 if sourceVersionPairMarked(v,other){return sourceVersionComparisonRequired(v,other)== -1}
	return VersionComparator.Compare(v.version, other.version) == -1
}

func (v *Version) Le(other *Version) bool {
 if sourceVersionPairMarked(v,other){return sourceVersionComparisonRequired(v,other)<=0}
	return VersionComparator.Compare(v.version, other.version) <= 0
}

func (v *Version) Equals(other *Version) bool { if sourceVersionPairMarked(v,other){same,k:=sourceVersionEqual(v,other);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Version equality unavailable"})};return same};return v.version == other.version }

func (v *Version) Caret(other *Version) bool {
 if sourceVersionPairMarked(v,other){same,k:=sourceVersionCaret(v,other);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Version caret unavailable"})};return same}
	return strings.HasPrefix(v.version, other.String()+".") || v.Equals(other)
}

func (v *Version) String() string { if v.sourceVersion!=nil{v.requireSourceVersion();return v.sourceVersion.toString};return v.version }

func (*Version) ProductPrefix() string { return "Version" }

func (v *Version) ProductElements() []any { if v.sourceVersion!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Version product held"})};return []any{v.version} }
