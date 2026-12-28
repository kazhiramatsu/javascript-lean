import Test262RegExpPropertiesRealm

/-! Extract the @@species getter as data from a freshly allocated
descriptor, then call that getter with a separate empty object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpProperties
open Objects
open StringScripts (World proto)
open StringMatchIterator (ctor species speciesGetter native)
open RegExpMatch (Lookup Resolved resolved)
open RegExpIterator (globalId callId)
open PrimitiveHome (key)
open RegExpSource (objectCtor getOwn)

def receiver := initial.allocate (proto 0)
def path : List Lookup :=
  [⟨globalId,key "Object",.object objectCtor⟩,
   ⟨objectCtor,key "getOwnPropertyDescriptor",.object getOwn⟩,
   RegExpModifier.ctorName] ++ RegExpMatch.symbol "species" Symbols.Constant.species.id

def desc := Descriptor.accessor (some speciesGetter) none false true
def record := receiver.2.allocate (IntrinsicOwn.materialize 0 desc)
def method : Lookup := ⟨speciesGetter,key "call",.object callId⟩

theorem returns_this (v : Objects.Value) (h : World) (args : List Objects.Value) :
    native {} speciesGetter v args h = (.normal v,h) := rfl

structure Extracted : Prop where
  fresh : initial.node receiver.1 = none
  object : receiver.2.node receiver.1 = some (proto 0)
  named : Resolved receiver.2 path
  query : IntrinsicOwn.getOwnDescriptor receiver.2 ctor 0 species =
    some (.normal (.object record.1),record.2)
  allocated : IntrinsicOwn.Fresh receiver.2 record.2 0 record.1 desc
  property : IntrinsicOwn.Reads record.2 record.1 IntrinsicOwn.Part.getter.key (.object speciesGetter)
  resolved : method.Read record.2
  invoked : native {} speciesGetter (.object receiver.1) [] record.2 =
    (.normal (.object receiver.1),record.2)
  preserved : record.2.node receiver.1 = some (proto 0)
  distinct : receiver.1 ≠ speciesGetter

theorem extracted : Extracted := by
  have allocated := IntrinsicOwn.created receiver.2 0 desc
  have obj := initial.node_allocate (proto 0)
  exact ⟨initial.allocate_fresh _,obj,resolved rfl,rfl,allocated,
    allocated.read (f := .getter) rfl,method.read rfl,returns_this ..,allocated.preserves obj,
    by decide⟩

end JsProof.Test262.RegExpProperties
