import Test262GlobalLayerFlow
import Test262IntrinsicOwnMaterialize
import Test262Globals

/-!
The global property denotes the realm Array intrinsic. A lexical declaration shadows it without affecting the property. Reify the descriptor into a fresh ordinary object and perform the three observed reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalLayer
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)

def arrayKey := key "Array"
def other := key "descriptor"
def arrayDescriptor := Descriptor.data (.object 3) true false true
def realm : Env := ⟨({} : Object).put arrayKey arrayDescriptor,[]⟩
def arrayHeap := ((initial realm.target).allocate (GeneratorMeta.fn 1 "Array" 1)).2

def Callable (h : Heap Unit) (i : ObjectId) :=
  Properties.intrinsicArity "Array" = some 1 ∧ h.node i = some (GeneratorMeta.fn 1 "Array" 1)

def EachRead (t : Heap Unit) (j : ObjectId) :=
    IntrinsicOwn.Reads t j (key "configurable") (.primitive (.flag true)) ∧
    IntrinsicOwn.Reads t j (key "enumerable") (.primitive (.flag false)) ∧
    IntrinsicOwn.Reads t j (key "writable") (.primitive (.flag true))

def ArrayShadow (strict : Bool) :=
  let goal := TopLevel.Goal.script strict
  let pre := pending realm arrayKey true
  let e := pending pre other true
  let t := installed e arrayKey true .undef
  reserve strict realm arrayKey true = some pre ∧
  reserve strict pre other true = some e ∧
  e.initialize arrayKey .undef = some t ∧
  t.read goal arrayKey = some .undef ∧
  t.target = realm.target ∧ goal.thisValue 2 = .object 2 ∧
  Callable arrayHeap 3 ∧ IntrinsicOwn.Reads arrayHeap 2 arrayKey (.object 3) ∧
  (∃ j h, IntrinsicOwn.getOwnDescriptor arrayHeap 2 0 arrayKey =
        some (.normal (.object j),h) ∧
      IntrinsicOwn.Fresh arrayHeap h 0 j arrayDescriptor ∧
      t.initialize other (.object j) = some (installed t other true (.object j)) ∧
      (installed t other true (.object j)).read goal other = some (.object j) ∧
      (installed t other true (.object j)).read goal arrayKey = some .undef ∧
      EachRead h j)

theorem arrayShadow (strict : Bool) : ArrayShadow strict := by
  have node : arrayHeap.node 2 = some realm.target := rfl
  have d : realm.target.own arrayKey = some arrayDescriptor := rfl
  obtain ⟨j,h,call,fresh⟩ := IntrinsicOwn.returned node d 0
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,IntrinsicOwn.reads node d,j,h,call,
    fresh,rfl,rfl,rfl,?_,?_,?_⟩
  · exact fresh.read (f := .configurable) rfl
  · exact fresh.read (f := .enumerable) rfl
  · exact fresh.read (f := .writable) rfl

end JsProof.Test262.GlobalLayer
