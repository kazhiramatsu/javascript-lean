import FlowForOfTrace

/-!
A bounded execution stops at the first halt and blocks if the budget is
exhausted earlier. It reflects every finite execution up to the budget.
A continuation can observe both result components and the complete state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfComposition
open Flow.Linear
open AnnexEvalComposition (Trace)
open ForOf (Exit Fault ReturnMethod ReturnResult Cleanup)
variable {S : Type} {s t : S}
open ForOf (Engine Pull Cause Progress Final Scalar)
open Flow.LinearRecurrence (Decision Path resume)
variable {a : Actions S} {m : Engine S} {labels : List String} {v : Scalar} {q : Head}
  {n k : Nat} {r : Final S}


def pump (a : Actions S) (labels : List String) (fuel : Nat) (v : Scalar) : Code S Result :=
  ClassicForComposition.settle (step a labels) fuel (.inr v)

theorem pump_iff :
    Trace (pump a labels k v) s (r.why,r.exit) r.state ↔
      ∃ n, n ≤ k ∧ Execution a labels n v s r := by
  rw [pump,ClassicForComposition.settle_iff]
  exact exists_congr fun _ => and_congr Iff.rfl Flow.LinearRecurrence.resume_iff.symm

theorem pump_result (model : Models a m) :
    Trace (pump a labels k v) s (r.why,r.exit) r.state ↔ ForOf.pump m labels k v s = some r :=
  pump_iff.trans ((exists_congr fun _ =>
    and_congr Iff.rfl (execution_iff model)).trans ForOf.pump_iff.symm)

theorem pump_eq (model : Models a m) (labels : List String) (k : Nat) (v : Scalar) (s : S) :
    effect (pump a labels k v) s =
      (ForOf.pump m labels k v s).map fun result => ((result.why,result.exit),result.state) := by
  cases h : ForOf.pump m labels k v s with
  | some result => exact trace_iff.mp ((pump_result model).mpr h)
  | none =>
    cases eq : effect (pump a labels k v) s with
    | none => rfl
    | some pair =>
      obtain ⟨⟨why,exit⟩,t⟩ := pair
      have impossible := (pump_result model (r := ⟨why,exit,t⟩)).mp (trace_iff.mpr eq)
      rw [h] at impossible;cases impossible

theorem continue_iff {A : Type} {f : Result → Code S A} {out : A} :
    Trace ((pump a labels k v).bind f) s out t ↔
      ∃ n r, n ≤ k ∧ Execution a labels n v s r ∧ Trace (f (r.why,r.exit)) r.state out t := by
  rw [Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨why,exit⟩,u,first,last⟩
    obtain ⟨n,le,ran⟩ := (pump_iff (r := ⟨why,exit,u⟩)).mp (Flow.VM.execution_iff.mpr first)
    exact ⟨n,_,le,ran,Flow.VM.execution_iff.mpr last⟩
  · rintro ⟨n,r,le,ran,last⟩
    exact ⟨_,_,Flow.VM.execution_iff.mp (pump_iff.mpr ⟨n,le,ran⟩),
      Flow.VM.execution_iff.mp last⟩

theorem budget (model : Models a m) (ran : Execution a labels n v s r) :
    Trace (pump a labels k v) s (r.why,r.exit) r.state ↔ n ≤ k :=
  (pump_result model).trans ((execution_iff model).mp ran).exact

end JsProof.Test262.ForOfComposition
