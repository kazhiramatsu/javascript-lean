import FlowAnnexEvalCells
import Test262ReturnFlowCall

/-!
A statement list carries the prior value only across an empty result.
The return boundary consumes a return or propagates a throw with its
poststate. A branch aimed outside the function cannot escape as a value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ReturnFlowComposition
open Flow.Linear
open AnnexEvalComposition (Trace)
open TryFlow (Action Discharged)
variable {S V : Type} {s t : S} {a b : Action S V}
  {x y : Code S (TryFlow.Result V)} {out : TryFlow.Result V}
  {unset : V} {answer : Except V V}


def follow (x y : Code S (TryFlow.Result V)) :=
  x.bind fun r =>
    match r with
    | .normal prior => y.bind fun q => .done (BlockAbrupt.fill prior q)
    | other => .done other

theorem follow_eq (left : ∀ s, effect x s = a s) (right : ∀ s, effect y s = b s) (s : S) :
    effect (follow x y) s = BlockAbrupt.follow a b s := by
  rw [follow,sequence,left,BlockAbrupt.follow]
  apply continue_eq
  rintro ⟨r,u⟩
  cases r with
  | normal prior =>
    dsimp only
    rw [sequence,right]; rfl
  | _ => rfl

theorem follow_iff (left : ∀ s, effect x s = a s) (right : ∀ s, effect y s = b s) :
    Trace (follow x y) s out t ↔ BlockAbrupt.Followed a b s (out,t) := by
  rw [Trace,trace_iff,follow_eq left right,BlockAbrupt.follow_iff]

theorem returned {v : V} (hit : Trace x s (.returned v) t) :
    Trace (follow x y) s (.returned v) t :=
  AnnexEvalComposition.bind_iff.mpr
    ⟨_,_,hit,AnnexEvalComposition.done_iff.mpr ⟨rfl,rfl⟩⟩

def invoke (unset : V) (body : Code S (TryFlow.Result V)) : Code S (Except V V) :=
  body.bind fun r => fetch (TryFlow.discharge unset r) .done

theorem invoke_eq (body : ∀ s, effect x s = a s) (unset : V) (s : S) :
    effect (invoke unset x) s = ReturnFlow.invoke unset a s := by
  rw [invoke,sequence,body,ReturnFlow.invoke]
  apply continue_eq
  rintro ⟨r,u⟩
  exact Flow.Linear.lookup (TryFlow.discharge unset r) .done u

theorem invoke_iff (body : ∀ s, effect x s = a s) :
    Trace (invoke unset x) s answer t ↔ ReturnFlow.Invocation unset a s answer t := by
  rw [Trace,trace_iff,invoke_eq body,ReturnFlow.invoke_iff]

theorem called_iff :
    Trace (invoke unset x) s answer t ↔
      ∃ r, Trace x s r t ∧ Discharged unset r answer := by
  rw [invoke,AnnexEvalComposition.bind_iff]
  constructor
  · rintro ⟨r,u,hit,discharge⟩
    rw [Trace,trace_iff,Flow.Linear.lookup] at discharge
    cases h : TryFlow.discharge unset r with
    | none => rw [h] at discharge; cases discharge
    | some val =>
      rw [h] at discharge
      cases discharge
      exact ⟨r,hit,TryFlow.discharge_iff.mp h⟩
  · rintro ⟨r,hit,d⟩
    refine ⟨r,t,hit,?_⟩
    rw [TryFlow.discharge_iff.mpr d]
    exact trace_iff.mpr rfl

end JsProof.Test262.ReturnFlowComposition
