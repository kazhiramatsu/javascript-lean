import Test262RegExpKind
import ObjectTag
import Test262RegExpMark

/-! ECMA-262 (2025) §§22.2.4–22.2.6. Complete the observed method
paths in the intrinsic projection. RegExp.prototype has no matcher.
Calling the inherited constructor with no arguments instead creates
a fresh, branded RegExp with an empty pattern and a zero lastIndex. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpHierarchy
open Objects
open PrimitiveHome (key)
open StringScripts (World State proto)
open StringFlags (prototype)
open RegExpIterator (functionPrototype callId)
open RegExpMatch (Lookup Resolved resolved)
open RegExpKind (Family)
open StringMatchIterator (ctor builtinExec)

def objectMethod : ObjectId := 3
def regExpMethod : ObjectId := RegExpKind.initial.heap.nodes.length

def initial : StringFlags.Realm :=
  let h := RegExpKind.initial.heap.setNode objectMethod (proto functionPrototype)
  let o := (h.node prototype).getD {}
  let t := h.setNode prototype (o.put Conversion.toStringKey (BoxedBrand.link regExpMethod))
  ⟨(t.allocate (proto functionPrototype)).2,{}⟩

def path (x : Family) := [x.global,x.prototype]
def factory : Lookup := ⟨prototype,key "constructor",.object ctor⟩
def toStringRef : Lookup := ⟨0,Conversion.toStringKey,.object objectMethod⟩
def callRef : Lookup := ⟨objectMethod,key "call",.object callId⟩
def execRef : Lookup := ⟨prototype,key "exec",.object builtinExec⟩

def input : RegExpModifier.Source := ⟨⟨[],none⟩,true⟩
def actual := StringFlags.create initial []
def sample := RegExpKind.receiver actual.2.heap actual.1
def origin : RegExpKind.Frame := ⟨initial.heap,RegExpKind.intrinsic,prototype⟩

structure Created : Prop where
  fresh : ∃ p, RegExpModifier.Entered initial input p sample.id actual.2
  converted : ∀ h, RegExpConstructor.convert (RegExpMatch.nativeOps initial.scope 0 none)
    h .undef = some (.normal [],h)
  nonRegExp : StringFlags.isRegExp initial.scope initial.heap .undef = some (.normal false,initial.heap)
  constructorRead : factory.Read initial.heap
  constructible : RegExpKind.intrinsic.constructor ctor = true
  matcher : StringFlags.original actual.2.scope sample.id = some []
  own : actual.2.heap.node sample.id = some StringFlags.literal
  distinct : sample.id ≠ prototype
  plain : RegExpKind.NonFunction sample

theorem created : Created := by
  refine ⟨?_,fun _ => rfl,rfl,factory.read rfl,rfl,rfl,rfl,by decide,RegExpKind.plain _ _⟩
  exact ⟨_,RegExpModifier.entered rfl⟩

structure Installed : Prop where
  root : Resolved initial.heap (path .regexp)
  inherited : Resolved initial.heap (path .object)
  borrowed : toStringRef.Read initial.heap
  method : callRef.Read initial.heap
  exec : execRef.Read initial.heap
  exception : Family.typeError.global.Read initial.heap
  absent : StringFlags.original initial.scope prototype = none

theorem installed : Installed :=
  ⟨resolved rfl,resolved rfl,toStringRef.read rfl,callRef.read rfl,execRef.read rfl,
    Lookup.read rfl,rfl⟩

theorem missing (ops : RegExpUnit.Ops State) (s : RegExpCore.Slots) (slot : s prototype = none)
    (arg : Objects.Value) :
    RegExpCore.exec ops s initial.heap (.object prototype) arg = some (.typeError,initial.heap) :=
  RegExpCore.unbranded slot _ _ _

end JsProof.Test262.RegExpHierarchy
