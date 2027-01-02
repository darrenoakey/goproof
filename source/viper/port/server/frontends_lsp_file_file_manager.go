// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2023 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/lsp/file/FileManager.scala

package server

import (
	"net/url"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type PathInfo struct {
	file_uri string
	uri      *url.URL
	path     *rt.Path
	filename string
}

func NewPathInfo(file_uri string) *PathInfo {
	p := &PathInfo{file_uri: file_uri}
	p.uri = Common.UriFromString(file_uri)
	p.path = Common.UriToPath(p.uri)
	p.filename = p.path.GetFileName().String()
	return p
}
func (p *PathInfo) File_uri() string     { return p.file_uri }
func (p *PathInfo) Uri() *url.URL        { return p.uri }
func (p *PathInfo) Path() *rt.Path       { return p.path }
func (p *PathInfo) Filename() string     { return p.filename }
func (*PathInfo) ProductPrefix() string  { return "PathInfo" }
func (p *PathInfo) ProductElements() []any { return []any{p.file_uri} }

type ManagesLeaf interface {
	Is_ManagesLeaf()
	// Root: If this file is a root, this is the relevant lsp data for the file. If
	// this file is a leaf, this `LeafManager` is disabled and the lsp data is
	// handled by a duplicated `LeafManager` owned by the root of the project.
	Root() *LeafManager

	File() *PathInfo
	Content() *FileContent
	Coordinator() *ClientCoordinator

	File_uri() string
	Unescape(uri string) string
	Filename() string
	Path() *rt.Path

	ResetDiagnostics(first bool)
	ResetContainers(first bool)
	AddDiagnostic(first bool, vs []*Diagnostic)

	// GetInFuture is getInFuture[T] with T erased; see ManagesLeaf_GetInFuture.
	GetInFuture(f func() any) JobFuture[any]
}

// ManagesLeafBase holds the concrete members of trait ManagesLeaf.
type ManagesLeafBase struct {
	rt.SelfHolder
}

func (*ManagesLeafBase) Is_ManagesLeaf()       {}
func (b *ManagesLeafBase) File() *PathInfo       { return b.Self().(ManagesLeaf).Root().File() }
func (b *ManagesLeafBase) Content() *FileContent { return b.Self().(ManagesLeaf).Root().Content() }
func (b *ManagesLeafBase) Coordinator() *ClientCoordinator {
	return b.Self().(ManagesLeaf).Root().Coordinator()
}
func (b *ManagesLeafBase) File_uri() string { return b.Self().(ManagesLeaf).File().File_uri() }

// Unescape: The `file_uri` we have from VS Code has the `:` after the windows drive
// letter encoded as `%3A`. Viper doesn't do this, so hack here to allow for
// string comparisons.
func (*ManagesLeafBase) Unescape(uri string) string { return strings.Replace(uri, "%3A", ":", 1) }
func (b *ManagesLeafBase) Filename() string           { return b.Self().(ManagesLeaf).File().Filename() }
func (b *ManagesLeafBase) Path() *rt.Path             { return b.Self().(ManagesLeaf).File().Path() }

// typedFuture gives an erased future its static result type back.
type typedFuture[T any] struct{ inner JobFuture[any] }

func (f typedFuture[T]) Done() <-chan struct{} { return f.inner.Done() }
func (f typedFuture[T]) Value() (T, error) {
	v, err := f.inner.Value()
	if err != nil {
		var zero T
		return zero, err
	}
	return rt.As[T](v), nil
}

// ManagesLeaf_GetInFuture is the typed call self.getInFuture[T](f).
func ManagesLeaf_GetInFuture[T any](self ManagesLeaf, f func() T) JobFuture[T] {
	return typedFuture[T]{self.GetInFuture(func() any { return f() })}
}

type FileManager struct {
	MessageHandlerBase
	root   *LeafManager
	ec     VerificationExecutionContext
	isOpen bool
}

func NewFileManager(root *LeafManager, executor VerificationExecutionContext) *FileManager {
	// `ec` overrides a member the trait bodies may read, hence it is set before they run, like the parameters.
	m := &FileManager{root: root, ec: executor}
	m.InitMessageHandler(m)
	m.isOpen = true
	return m
}
func (m *FileManager) Root() *LeafManager               { return m.root }
func (m *FileManager) Ec() VerificationExecutionContext { return m.ec }
func (m *FileManager) IsOpen() bool                     { return m.isOpen }
func (m *FileManager) SetIsOpen(isOpen bool)            { m.isOpen = isOpen }
func (*FileManager) ProductPrefix() string            { return "FileManager" }
func (m *FileManager) ProductElements() []any           { return []any{m.root} }

func (m *FileManager) Close() {
	m.TeardownProject()
	m.StopRunningVerification()
}

type FileManagerObjT struct{ _ byte }

var FileManagerObj = &FileManagerObjT{}

func (*FileManagerObjT) Apply(file_uri string, coordinator *ClientCoordinator, c rt.Option[string], executor VerificationExecutionContext) *FileManager {
	file := NewPathInfo(file_uri)
	// In some cases the IDE doesn't send the content to use, then load it ourselves.
	// Note that the file may have been deleted in the meantime!
	fileContent := c.GetOrElse(func() string {
		loaded, err := silver.DiskLoaderObj.LoadContent(file.Path())
		if err != nil {
			return ""
		}
		return loaded
	})
	content := FileContentObj.Apply(file.Path(), fileContent)
	return NewFileManager(NewLeafManager(file, coordinator, content), executor)
}
