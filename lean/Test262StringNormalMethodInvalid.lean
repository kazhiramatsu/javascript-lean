import Test262StringNormalMethodRealm

/-! Rejected form arguments result in a fresh RangeError in the same
realm. The continuation of normalize is unreachable, but an assertion
following assert.throws still runs with the updated heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StringNormalMethod
open Objects
open Strings
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open StringNormalize (site)
open StringCalls (ops origin)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open PrimitiveHome (key)
open BoxedBrand (link)

def ctor : Lookup := ⟨globalId,key "RangeError",.object rangeCtor⟩
def expectedError (i : ObjectId) : Lookup := ⟨i,key "constructor",.object rangeCtor⟩
def thunk (h : World) := (h.allocate fn).2
def fault := RegExpFault.fault rangeProto

def rejectForm (h : World) (s form : Text) : Option World := do
  if ctor.check h && (Entrance.form form).isNone then
    let (.normal method,t) ← site.lookup (thunk h) (text s) | none
    if method = site.value then
      let (.error .rangeError,v) ← Normalization.run 8 ops t (text s) (some (text form)) | none
      let (j,w) := v.allocate fault
      if (expectedError j).check w then some w else none
    else none
  else none

structure Rejected (h : World) (s form : Text) (out : World) : Prop where
  constructorRead : ctor.Read h
  arrow : h.node h.nodes.length = none ∧ (thunk h).node h.nodes.length = some fn
  invalid : ∀ f : Entrance.Form, form ≠ f.units
  effects : ∃ t v j, StringMethodLoan.Resolved site (thunk h) (text s) t ∧
    Entrance.Stopped ops t (text s) (some (text form)) .rangeError v ∧
    v.allocate fault = (j,out) ∧ v.node j = none ∧ out.node j = some fault ∧
    (expectedError j).Read out

theorem rejected (hit : rejectForm h s form = some out) : Rejected h s form out := by
  unfold rejectForm at hit
  split at hit
  next ok =>
    obtain ⟨found,bad⟩ := Bool.and_eq_true_iff.mp ok
    have invalid : Entrance.form form = none := by
      cases e : Entrance.form form with
      | none => rfl
      | some => rw [e] at bad;cases bad
    obtain ⟨_,lookup,rest⟩ := Assign.bind_some_iff.mp hit
    split at rest
    next method t =>
      split at rest
      next same =>
        subst method
        obtain ⟨_,call,tail⟩ := Assign.bind_some_iff.mp rest
        split at tail
        next v =>
          dsimp only at tail
          split at tail
          next checked =>
            cases tail
            exact ⟨Lookup.read found,⟨h.allocate_fresh fn,h.node_allocate fn⟩,
              Entrance.rejected.mp invalid,t,v,_,StringMethodLoan.resolved lookup,
              Normalization.failure_iff.mp call,rfl,v.allocate_fresh fault,v.node_allocate fault,
              Lookup.read checked⟩
          next => cases tail
        next => cases tail
      next => cases rest
    next => cases rest
  next => cases hit

end JsProof.Test262.StringNormalMethod
