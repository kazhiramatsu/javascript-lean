import Test262BlockAbruptSequence
import Test262TryFinallyCall

/-!
An ordinary [[Call]] consumes a return completion, including an explicit undefined. A normal implicit return uses the fallback value. Subsequent statements cannot replace the return or mutate the store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReturnFlow
open GeneratorMeta (unpack repack)
open TryFlow (Action Discharged)
open BlockAbrupt (follow)

variable {S V : Type}

def invoke (unset : V) (body : Action S V) (s : S) : Option (Except V V × S) := do
  let (result,t) ← body s
  let out ← TryFlow.discharge unset result
  pure (out,t)

def Invocation (unset : V) (body : Action S V) (s : S) (answer : Except V V) (t : S) :=
  ∃ result, body s = some (result,t) ∧ Discharged unset result answer

theorem invoke_iff {unset : V} {body : Action S V} {s t answer} :
    invoke unset body s = some (answer,t) ↔ Invocation unset body s answer t := by
  constructor
  · intro called
    obtain ⟨⟨r,u⟩,ran,called⟩ := unpack called
    obtain ⟨out,discharged,called⟩ := unpack called
    cases called
    exact ⟨r,ran,TryFlow.discharge_iff.mp discharged⟩
  · rintro ⟨r,h,d⟩
    exact repack h (repack (TryFlow.discharge_iff.mpr d) rfl)

theorem unique {unset : V} {body : Action S V} {s t u x y}
    (a : Invocation unset body s x t) (b : Invocation unset body s y u) :
    x = y ∧ t = u :=
  Prod.mk.inj (Option.some.inj ((invoke_iff.mpr a).symm.trans (invoke_iff.mpr b)))

def leave (v : V) : Action S V := fun s => some (.returned v,s)

theorem returns {body : Action S V} {s t x} (hit : body s = some (.returned x,t))
    (unset : V) : Invocation unset body s (.ok x) t :=
  ⟨.returned x,hit,.returned⟩

theorem preempts {body : Action S V} {s t x} (hit : body s = some (.returned x,t))
    (tail : Action S V) (unset : V) : Invocation unset (follow body tail) s (.ok x) t :=
  returns (BlockAbrupt.returned hit _) unset

theorem without_expression (unset : V) (tail : Action S V) (s : S) :
    invoke unset (follow (leave unset) tail) s = some (.ok unset,s) :=
  invoke_iff.mpr (preempts rfl tail _)

theorem preserves_previous {before : Action S V} {s t slot}
    (done : before s = some (.normal slot,t)) (value unset : V) :
    Invocation unset (follow before (leave value)) s (.ok value) t := by
  apply returns
  cases slot <;> exact BlockAbrupt.follow_iff.mpr (.more (q := .returned value) (u := t) done rfl)

end JsProof.Test262.ReturnFlow
