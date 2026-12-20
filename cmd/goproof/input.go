package main

import "github.com/darrenoakey/goproof/internal/gateinput"

type (
	Target     = gateinput.Target
	FuncInfo   = gateinput.FuncInfo
	Source     = gateinput.Source
	Manifest   = gateinput.Manifest
	Obligation = gateinput.Obligation
	Assumption = gateinput.Assumption
	Finding    = gateinput.Finding
)

var (
	LoadSource   = gateinput.LoadSource
	LoadManifest = gateinput.LoadManifest
	Lock         = gateinput.Lock
	Audit        = gateinput.Audit
	fileSHA      = gateinput.FileSHA
)
