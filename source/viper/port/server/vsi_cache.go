// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/vsi/Cache.scala

package server

import (
	"crypto/sha1"
	"encoding/hex"
	"sort"
	"strings"
	"time"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// The cache infrastructure is a nested, mutable Map. The maps can be described in terms of
// their key and values as follows:  (FileName -> (hashString -> cacheEntries)).
//
// The inner map is referred to as the fileCache. As the name indicates, it stores, for each
// file, a number of hashes and corresponding cache entries.
type FileKey = string
type MemberHash = string
type FileCache = rt.Map[MemberHash,[]*CacheEntry]
type CacheMap = rt.Map[FileKey,FileCache]
type ProgramHash = string
type DependencyHash = string
type DependencyMap = rt.Map[MemberHash,DependencyHash]

// The goal of this generic caching trait is to provide:
//
// A) a storing system that can decide whether or not stored resources are valid.
//
// in order to implement:
//
// B) A simple caching API
//
// A verification server should - very bluntly expressed - take a program and return a
// (potentially empty) set of errors. This process is assumed to be deterministic. I.e.,
// verifying the same program twice results in the exact same verification result. Of course,
// changing the program is likely to change the verification outcome. However, it may well be
// that the outcome will not completely change. E.g., if a program consists of two totally
// independent methods, changing the first may have absolutely no effect on the verification
// results of the second. In such a situation, resources can be economized by storing the
// results, reverifying only the first method and not reverifying the second. This requires a
// storage system that can:
//
//   1) store verification results for individual program members
//   2) decide whether or not stored results are still valid if the program is changed.
//
// Once such a system is in place it can be used to implement a simple API. This API should take
// a program P, analyse it, transforms it and return a program P' as well as a set of
// verification results. This program should thereby have been transformed in such a way that a
// verifier may not perform unnecessary verifications on its members.
type Cache interface {
	Is_Cache()
	String() string
	Cache_() CacheMap
	SetCache_(CacheMap)
	Program_cache_() rt.Map[ProgramHash,DependencyMap]
	SetProgram_cache_(rt.Map[ProgramHash,DependencyMap])
	Retrieve(fileKey string,input Ast)rt.Tuple2[Ast,[]*CacheEntry]
	Get(fileKey,concerningHash,dependencyHash string)rt.Option[*CacheEntry]
	Update(fileKey string,key CacheableMember,dependencies []Member,content CacheContent)[]*CacheEntry
	ForgetFile(fileKey string)rt.Option[string]
	ResetCache()bool
}
type CacheBase struct {
	rt.SelfHolder
	cache_ CacheMap
	programCache_ rt.Map[ProgramHash,DependencyMap]
}
func (b *CacheBase) InitCache(self Cache){
	b.InitSelf(self)
	b.cache_=rt.EmptyMap[FileKey,FileCache]()
	b.programCache_=rt.EmptyMap[ProgramHash,DependencyMap]()
}
func (*CacheBase) Is_Cache(){}
func(b *CacheBase) String()string{return rt.Str(b.cache_)}
func(b *CacheBase) Cache_()CacheMap{return b.cache_}
func(b *CacheBase) SetCache_(value CacheMap){b.cache_=value}
func(b *CacheBase) Program_cache_()rt.Map[ProgramHash,DependencyMap]{return b.programCache_}
func(b *CacheBase) SetProgram_cache_(value rt.Map[ProgramHash,DependencyMap]){b.programCache_=value}

// This method transforms a program and returns verification results based on the cache's
// current state.
//
// The input and out put program should be equivalent with respect to verification, but they
// might differ in their AST. In particular, the output program should will be transformed in
// such a way that verifying it is faster than verifying the input program.
//
// The method also returns previously cached verification result for members of the AST that
// hit the cache.
func(b *CacheBase) Retrieve(fileKey string,input Ast)rt.Tuple2[Ast,[]*CacheEntry]{
	var cacheEntries []*CacheEntry
	var concerningsToCache,concerningsToVerify []CacheableMember
	// read errors from cache
	cacheableMembers:=input.Decompose()

	// The upstream SHA-1 value is only a cache key, not a security mechanism.
	digest:=sha1.Sum([]byte(input.String()))
	inputProgramHex:=hex.EncodeToString(digest[:])
	depMap,found:=b.programCache_.Get(inputProgramHex).Unpack()
	if !found{
		depMap=rt.EmptyMap[MemberHash,DependencyHash]()
		for _,member:=range cacheableMembers{
			concerningHash:=member.Hash()
			dependencyHash:=b.calculateDependencyHash(member,member.GetDependencies(input))
			depMap=depMap.Updated(concerningHash,dependencyHash)
		}
		b.programCache_=b.programCache_.Updated(inputProgramHex,depMap)
	}

	for _,member:=range cacheableMembers{
		concerningHash:=member.Hash()
		dependencyHash:=depMap.Apply(concerningHash)
		if matchedEntry,ok:=b.Get(fileKey,concerningHash,dependencyHash).Unpack();ok{
			matchedEntry.SetLastAccessed(time.Now().UTC())
			concerningsToCache=append(concerningsToCache,member.Transform())
			cacheEntries=append(cacheEntries,matchedEntry)
		}else{
			// Nothing in cache; request verification.
			concerningsToCache=append(concerningsToCache,member)
		}
	}
	allConcernings:=rt.Concat(concerningsToCache,concerningsToVerify)
	return rt.T2(input.Compose(allConcernings),cacheEntries)
}

// Utility function to retrieve entries for single members.
func(b *CacheBase) Get(fileKey,concerningHash,dependencyHash string)rt.Option[*CacheEntry]{
	rt.Assert(any(concerningHash)!=nil,nil)
	if fileCache,ok:=b.cache_.Get(fileKey).Unpack();ok{
		if cacheEntries,ok:=fileCache.Get(concerningHash).Unpack();ok{
			for _,entry:=range cacheEntries{
				if entry.DependencyHash()==dependencyHash{return rt.Some(entry)}
			}
		}
	}
	return rt.None[*CacheEntry]()
}

// This function updates the cache's state by adding/updating entries.
//
// All cacheable member that were (re-)verified in this verification attempt must be cached.
// This obviously requires the cacheable member itself as well as the content that's to be
// stored.
//
// Additionally, a list of dependencies must be passed. This list is used to compute the
// dependency hash, which is used to determine the validity of a cache entry.
func(b *CacheBase) Update(fileKey string,key CacheableMember,dependencies []Member,content CacheContent)[]*CacheEntry{
	concerningHash:=key.Hash()
	dependencyHash:=b.calculateDependencyHash(key,dependencies)
	newEntry:=NewCacheEntry(key.Hash(),content,dependencyHash,time.Now().UTC(),time.Now().UTC())
	rt.Assert(any(concerningHash)!=nil,nil)
	if fileCache,ok:=b.cache_.Get(fileKey).Unpack();ok{
		existingEntries:=fileCache.GetOrElse(concerningHash,func()[]*CacheEntry{return nil})
		updatedEntries:=rt.Prepend(newEntry,existingEntries)
		updatedFileCache:=fileCache.Updated(concerningHash,updatedEntries)
		b.cache_=b.cache_.Updated(fileKey,updatedFileCache)
		return updatedEntries
	}
	// if file not in cache yet, create new map entry for it. Recall the function.
	b.cache_=b.cache_.Updated(fileKey,rt.EmptyMap[MemberHash,[]*CacheEntry]())
	return b.Self().(Cache).Update(fileKey,key,dependencies,content)
}

// Resets the cache for a particular file.
func(b *CacheBase) ForgetFile(fileKey string)rt.Option[string]{
	key:=rt.None[string]()
	if b.cache_.Get(fileKey).IsDefined(){key=rt.Some(fileKey)}
	b.cache_=b.cache_.Removed(fileKey)
	return key
}

// Resets the entire cache.
func(b *CacheBase) ResetCache()bool{
	b.programCache_=rt.EmptyMap[ProgramHash,DependencyMap]()
	b.cache_=rt.EmptyMap[FileKey,FileCache]()
	return true
}

// Returns a hash that contains the hashes of all dependencies as well as member's hash.
// The ordering of `dependencies` does not matter because the resulting hashes will be sorted.
func(*CacheBase) calculateDependencyHash(member CacheableMember,dependencies []Member)string{
	hashes:=make([]string,len(dependencies))
	for i,d:=range dependencies{hashes[i]=d.Hash()}
	// sort these hashes such that we do not rely on the ordering of members / dependencies in the AST
	sort.Strings(hashes)
	return silver.CacheHelper.BuildHash(member.Hash()+strings.Join(hashes," "))
}

// This case class represents a cache entry.
//
// An must contain three pieces of information:
//
//    - Which cacheable AST member the entry is for.
//    - What the cache will store for that cacheable member.
//    - A dependency hash for that cacheable member at the time it is stored.
//
//  The dependency hash reflects the state of the dependencies at the time when the entry was
//  created. If, at some point, a members dependency hash is no longer equal to the one stored
//  here, the entry is no longer valid.
type CacheEntry struct {
	concerningHash string
	content CacheContent
	dependencyHash string
	created time.Time
	lastAccessed time.Time
}
func NewCacheEntry(concerningHash string,content CacheContent,dependencyHash string,created,lastAccessed time.Time)*CacheEntry{
	return &CacheEntry{concerningHash,content,dependencyHash,created,lastAccessed}
}
func(e *CacheEntry) ConcerningHash()string{return e.concerningHash}
func(e *CacheEntry) Content()CacheContent{return e.content}
func(e *CacheEntry) DependencyHash()string{return e.dependencyHash}
func(e *CacheEntry) Created()time.Time{return e.created}
func(e *CacheEntry) LastAccessed()time.Time{return e.lastAccessed}
func(e *CacheEntry) SetLastAccessed(v time.Time){e.lastAccessed=v}
func(*CacheEntry) ProductPrefix()string{return "CacheEntry"}
func(e *CacheEntry) ProductElements()[]any{return []any{e.concerningHash,e.content,e.dependencyHash,e.created,e.lastAccessed}}

// ===== AUXILIARY TRAITS ==================================================================

// This trait is a generic wrapper for cache content. It must be extended in order to specify
// what the cache will hold.
//
// Typically, this will hold client-specific verification results.
type CacheContent interface{Is_CacheContent()}
// This trait is a generic wrapper for an AST Members. It must be extended in order to specify
// what members an AST is made of.
type Member interface{
	Is_Member()
	// Must be implemented to return a hash String for this Member.
	Hash() string
}
// This trait is a generic wrapper for the subset of AST Members that are cacheable. It must be
// extended in order to specify which AST members are cacheable.
//
// Some languages for which caching is implemented in a verification server might not provide
// caching for each of its members. In Viper, for example, only members of type Methods are
// cacheable.
//
// A cacheable member, contrary to a normal member, must provide additional functionality. This
// comes in the form of the (abstract) methods transform and getDependencies.
type CacheableMember interface{
	Member
	Is_CacheableMember()
	// Must be implemented to transform this CacheableMember such that it is not reverified with
	// the backends used.
	//
	// A member for which verification results have been retrieved from the cache should not be
	// reverified. For this, a member must be transformed. The transformation should be done such
	// that it allows the verifier to distinguish between members that hit the cache (and do not
	// need verification) and members that missed the cache (and therefore do need reverification).
	Transform() CacheableMember
	// Must be implemented to return a list of members which this CacheableMember depends on, in
	// terms of verification.
	//
	// A member may hit the cache, but the attached verification results might be invalid. Reason
	// for this is that other members in the program might have changed in such a way that
	// they influenced this member's verification outcome. These influencing members are called
	// dependencies and need to be checked when retrieving a member's attached result from cache.
	GetDependencies(ast Ast)[]Member
}
// This trait is a generic wrapper for an AST.
type Ast interface{
	Is_Ast()
	String()string
	// Must be implemented to return and Ast given a list of transformed CacheableMembers and this
	// Ast.
	//
	// Potentially, only a subset of Member in an AST will be cacheable. In order for the cache to
	// know which these are, an Ast must implement a decompose method.
	Compose(cs []CacheableMember)Ast
	// Must be implemented to return a list of CacheableMembers for this Ast.
	//
	// * After content has been retrieved from the cache, the corresponding members must be
	// transformed, so as to not be reverified. These members must be reintroduced into the AST,
	// which is done by implementing the compose method.
	Decompose()[]CacheableMember
	// Must be implemented to decide whether an Ast is equal to this Ast in terms of verification.
	//
	// If it is known that a program is equal to one previously cached, the results should be
	// retrievable without delay. In particular, it should not be necessary to compute the
	// dependency list for each CacheableMembers when retrieving their results from the cache, as
	// equal programs imply equal dependency lists.
	//
	// Implementing this method in a non-trivial way is obviously difficult. Clients who do not
	// want to bother with this feature can simply return false for any pair of programs.
	Equals(other Ast)bool
}
