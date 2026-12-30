import Test262StringSplitTaggedObserve

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSplitTagged
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey arrayFn)

structure Program where
  base : Input
  length : Nat
  view : View
  expected : Text
  deriving Lean.ToExpr

def check (p : Program) : Bool :=
  match receive p.base with
  | none => false
  | some (i,h,ms) =>
    match invoke i h ms with
    | none => false
    | some (s,v) => observe s v p.length p.view p.expected

def Verified (p : Program) :=
  ∃ i h ms s v, Received p.base i h ms ∧ Invoked i h ms s v ∧
    Observed s v p.length p.view p.expected

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next => cases ok
  next i h ms ready =>
    split at ok
    next => cases ok
    next s v result => exact ⟨i,h,ms,s,v,received ready,invoked result,observed ok⟩

end JsProof.Test262.StringSplitTagged
