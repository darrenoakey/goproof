// Source: Silver src/main/scala/viper/silver/ast/utility/FileLoader.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// FileLoader is the interface for loading file contents.
// Scala Try[String] results are returned as (string, error), the shape rt.Try produces.
type FileLoader interface {
	Is_FileLoader()
	LoadContent(path *rt.Path) (string, error)
}

// DiskLoader loads file contents from disk.
type DiskLoader interface {
	FileLoader
	Is_DiskLoader()
}

// DiskLoaderBase holds the concrete implementation of DiskLoader.
type DiskLoaderBase struct {
	rt.SelfHolder
}

func (*DiskLoaderBase) Is_FileLoader() {}
func (*DiskLoaderBase) Is_DiskLoader() {}

func (b *DiskLoaderBase) LoadContent(path *rt.Path) (string, error) {
	return rt.Try(func() string {
		return path.ReadString()
	})
}

// DiskLoaderObjT is the object DiskLoader.
type DiskLoaderObjT struct {
	DiskLoaderBase
}

var DiskLoaderObj = newDiskLoaderObj()

func newDiskLoaderObj() *DiskLoaderObjT {
	x := &DiskLoaderObjT{}
	x.InitSelf(x)
	return x
}
