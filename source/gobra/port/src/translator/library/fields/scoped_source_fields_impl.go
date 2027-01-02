// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// Pinned FieldsImpl.scala15–28, PrimitiveGenerator.scala20–28.
// Separate dormant constructor; default translator config remains unchanged.
package fields

import (
    internal "gobra-direct/ast/ast_internal"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/translator/names"
    "gobra-direct/util/scalasilver"
    ast "gobra-direct/viper/silver"
)

// Only actual fresh Field products are emitted by this primitive generator.
// This is a typed view of its source Set[Member], not a general Member law.
type ScopedSourceFieldsImpl struct{
    ops *scalachamp.Ops[*ast.Field]
    generated scalachamp.Set[*ast.Field]
}

func NewScopedSourceFieldsImpl()*ScopedSourceFieldsImpl{
    ops,known:=scalachamp.NewOps(scalasilver.SourceFieldHash,scalasilver.SourceFieldEqual,scalasilver.SourceFieldSame)
    if !known{panic("source Field Set operations unavailable")}
    generated,known:=scalachamp.Empty(ops,scalachamp.SetFactory)
    if !known{panic("source Field Set initialization unavailable")}
    return &ScopedSourceFieldsImpl{ops:ops,generated:generated}
}

var _ Fields=(*ScopedSourceFieldsImpl)(nil)

func(f *ScopedSourceFieldsImpl) Field(t internal.Type,ctx Context)*ast.Field{
    // Actual call allocates a fresh Tuple2 after evaluating both fields;
    // the identity-keyed cached computation has no previous same input
    // occurrence. Its result is a fresh Field and singleton Vector.
    name,typ:=names.SerializeType(t),ctx.Typ(t)
    field:=ast.NewField(name,typ,ast.NoPosition,ast.NoInfo,ast.NoTrafos)
    // PrimitiveGenerator.apply: generatedMember ++= ss.toSet.
    // Vector.toSet invokes the source Set factory; then Set.concat uses
    // its actual compact/hash representation branch. No eager hash for
    // compact keys and no arbitrary native Set fallback.
    builder,known:=scalachamp.NewBuilder(f.ops,scalachamp.SetFactory)
    if !known||!builder.Add(field){panic("source generated Field Vector.toSet unavailable")}
    next,_,known:=scalachamp.Concat(f.generated,builder.Result())
    if !known{panic("source generated Field Set.concat unavailable")}
    f.generated=next
    return field
}

func(f *ScopedSourceFieldsImpl) Finalize(addMemberFn func(ast.Member)){
    // Snapshot the actual immutable Set before entering callbacks.
    // Reentrant generation cannot extend this iteration.
    if !f.generated.Each(func(field *ast.Field)bool{addMemberFn(field);return true}){
        panic("source generated Field Set iteration unavailable")
    }
}
