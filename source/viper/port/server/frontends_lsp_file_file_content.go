// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/frontends/lsp/file/FileContent.scala

package server

import (
	"strings"
	"unicode/utf16"
 "unicode/utf8"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type FileContent struct {
	silver.DiskLoaderBase
	path *rt.Path
	fileContent *rt.Buffer[string]
}
func NewFileContent(path *rt.Path) *FileContent {
	fc:=&FileContent{path:path,fileContent:rt.NewBuffer[string]()}
	fc.InitSelf(fc)
	return fc
}
func (f *FileContent) Path() *rt.Path {return f.path}
func (f *FileContent) FileContent() *rt.Buffer[string] {return f.fileContent}
func (*FileContent) ProductPrefix() string {return "FileContent"}
func (f *FileContent) ProductElements() []any {
	var path any
	if f.path!=nil {path=f.path}
	return []any{path}
}

type FileContentIter struct {
	fc *FileContent
	delta int
	currPos rt.Option[*LSPPosition]
}
func NewFileContentIter(fc *FileContent,delta int,currPos rt.Option[*LSPPosition]) *FileContentIter {
	return &FileContentIter{fc,delta,currPos}
}
func (i *FileContentIter) Fc() *FileContent {return i.fc}
func (i *FileContentIter) Delta() int {return i.delta}
func (i *FileContentIter) CurrPos() rt.Option[*LSPPosition] {return i.currPos}
func (i *FileContentIter) SetCurrPos(pos rt.Option[*LSPPosition]) {i.currPos=pos}
func (*FileContentIter) ProductPrefix() string {return "FileContentIter"}
func (i *FileContentIter) ProductElements() []any {return []any{i.fc,i.delta,i.currPos}}
func (i *FileContentIter) HasNext() bool {return i.currPos.IsDefined()}
func (i *FileContentIter) Next() rt.Tuple2[rune,*LSPPosition] {
	pos:=i.currPos.Get()
	char:=i.fc.GetCharAt(pos)
	pos.Character+=i.delta
	i.currPos=i.fc.Normalize(pos)
	return rt.T2(char,pos)
}

func (f *FileContent) Set(newContent string) {
	f.fileContent.Clear()
	f.fileContent.Append(strings.Split(newContent,"\n")...)
}
func (f *FileContent) LoadContent(path *rt.Path) (string,error) {
	if rt.Equal(f.path,path) {return strings.Join(f.fileContent.ToSeq(),"\n"),nil}
	return f.DiskLoaderBase.LoadContent(path)
}

// Java String slicing preserves individual UTF-16 units, including an isolated
// surrogate. Keep those units reversible across edits rather than replacing
// them as utf16.Decode does. Well-formed pairs still become ordinary UTF-8.
func fileContentUTF16(s string) []uint16 {
 units:=make([]uint16,0,len(s))
 for i:=0;i<len(s);{
  if i+2<len(s)&&s[i]==0xed&&s[i+1]>=0xa0&&s[i+1]<=0xbf&&s[i+2]&0xc0==0x80{
   units=append(units,uint16(s[i]&15)<<12|uint16(s[i+1]&63)<<6|uint16(s[i+2]&63))
   i+=3
   continue
  }
  r,n:=utf8.DecodeRuneInString(s[i:])
  i+=n
  if r<=0xffff{units=append(units,uint16(r))
  }else{hi,lo:=utf16.EncodeRune(r);units=append(units,uint16(hi),uint16(lo))}
 }
 return units
}
func fileContentFromUTF16(units []uint16)string{
 out:=make([]byte,0,len(units))
 for i:=0;i<len(units);i++{
  unit:=units[i]
  if unit>=0xd800&&unit<=0xdbff&&i+1<len(units)&&units[i+1]>=0xdc00&&units[i+1]<=0xdfff{
   out=utf8.AppendRune(out,utf16.DecodeRune(rune(unit),rune(units[i+1])))
   i++
  }else if unit>=0xd800&&unit<=0xdfff{
   out=append(out,byte(0xe0|(unit>>12)),byte(0x80|((unit>>6)&63)),byte(0x80|(unit&63)))
  }else{out=utf8.AppendRune(out,rune(unit))}
 }
 return string(out)
}
func fileContentUTF16Slice(s string,start,end int) string {
	chars:=fileContentUTF16(s)
	lo:=max(0,min(start,len(chars)))
	hi:=max(lo,min(end,len(chars)))
	return fileContentFromUTF16(chars[lo:hi])
}
func (f *FileContent) HandleChange(r *LSPRange,text string) {
	startLine:=r.Start.Line
	startStr:=fileContentUTF16Slice(f.fileContent.At(startLine),0,r.Start.Character)
	endLine:=r.End.Line
	endLineStr:=f.fileContent.At(endLine)
	endStr:=fileContentUTF16Slice(endLineStr,r.End.Character,len(fileContentUTF16(endLineStr)))
	lines:=strings.Split(fileContentFromUTF16(fileContentUTF16(startStr+text+endStr)),"\n")
	old:=f.fileContent.ToSeq()
	f.fileContent.Clear()
	f.fileContent.Append(old[:startLine]...)
	f.fileContent.Append(lines...)
	// patchInPlace clamps the number of replaced lines to be non-negative.
	f.fileContent.Append(old[startLine+max(endLine-startLine+1,0):]...)
}
func (f *FileContent) IterForward(pos *LSPPosition) *FileContentIter {return NewFileContentIter(f,1,f.Normalize(pos))}
func (f *FileContent) IterBackward(pos *LSPPosition) *FileContentIter {return NewFileContentIter(f,-1,f.Normalize(pos))}
func (f *FileContent) Normalize(pos *LSPPosition) rt.Option[*LSPPosition] {
	if pos.Line<0 || pos.Line>=f.fileContent.Len() {return rt.None[*LSPPosition]()}
	if pos.Character<0 {
		newPos:=&LSPPosition{pos.Line-1,pos.Character}
		for newPos.Line>=0 {
			newPos.Character+=len(fileContentUTF16(f.fileContent.At(newPos.Line)))+1
			if newPos.Character>=0 {return rt.Some(newPos)}
			newPos.Line--
		}
		return rt.None[*LSPPosition]()
	}
	if pos.Character>len(fileContentUTF16(f.fileContent.At(pos.Line))) {
		newPos:=&LSPPosition{pos.Line+1,pos.Character-len(fileContentUTF16(f.fileContent.At(pos.Line)))-1}
		for newPos.Line<f.fileContent.Len() && newPos.Character<=len(fileContentUTF16(f.fileContent.At(newPos.Line))) {
			newPos.Character-=len(fileContentUTF16(f.fileContent.At(newPos.Line)))+1
			newPos.Line++
		}
		if newPos.Line<f.fileContent.Len() {return rt.Some(newPos)}
		return rt.None[*LSPPosition]()
	}
	return rt.Some(&LSPPosition{pos.Line,pos.Character})
}
func (f *FileContent) GetCharAt(pos *LSPPosition) rune {
	line:=fileContentUTF16(f.fileContent.At(pos.Line))
	if pos.Character==len(line) {return '\n'}
	return rune(line[pos.Character])
}
func (f *FileContent) GetIdentAtPos(pos *LSPPosition) rt.Option[rt.Tuple2[string,*LSPRange]] {
	nPos,ok:=f.Normalize(pos).Unpack()
	if !ok {return rt.None[rt.Tuple2[string,*LSPRange]]()}
	back:=f.IterBackward(nPos)
	if back.HasNext() {back.Next()}
	start:=0
	for back.HasNext() {
		if !Common.IsIdentChar(back.Next().F1) {break}
		start++
	}
	startPos:=&LSPPosition{nPos.Line,nPos.Character-start}
	if !Common.IsIdentStartChar(f.GetCharAt(startPos)) {return rt.None[rt.Tuple2[string,*LSPRange]]()}
	forward:=f.IterForward(nPos)
	end:=0
	for forward.HasNext() {
		if !Common.IsIdentChar(forward.Next().F1) {break}
		end++
	}
	endPos:=&LSPPosition{nPos.Line,nPos.Character+end}
	if (start==0 && end==0) || f.InComment(nPos) {return rt.None[rt.Tuple2[string,*LSPRange]]()}
	ident:=fileContentUTF16Slice(f.fileContent.At(nPos.Line),startPos.Character,endPos.Character)
	return rt.Some(rt.T2(ident,&LSPRange{startPos,endPos}))
}
func (f *FileContent) InComment(pos *LSPPosition) bool {
	nPos,ok:=f.Normalize(pos).Unpack()
	if !ok {return false}
	isComment,noComment:=false,false
	it:=f.IterBackward(nPos)
	if !it.HasNext() {return false}
	prev:=it.Next()
	for it.HasNext() {
		current:=it.Next()
		currChar,p:=current.F1,current.F2
		prevChar:=prev.F1
		isComment=isComment || (p.Line==nPos.Line && currChar=='/' && prevChar=='/')
		isComment=isComment || (!noComment && currChar=='/' && prevChar=='*')
		noComment=noComment || (currChar=='*' && prevChar=='/')
		if isComment || (noComment && p.Line!=nPos.Line) {break}
		prev=current
	}
	return isComment
}

type FileContentObjT struct{ _ byte }
var FileContentObj=&FileContentObjT{}
func (*FileContentObjT) Apply(path *rt.Path,content string) *FileContent {
	fc:=NewFileContent(path)
	fc.Set(content)
	return fc
}

