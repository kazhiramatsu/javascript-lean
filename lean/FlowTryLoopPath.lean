import FlowTryLoopTick

/-!
Unbounded VM execution has one recursive request per old loop head,
including the terminating test. The bounded expression used by the
statement compiler has exactly the same threshold for success.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryLoopComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open TryFlowComposition (Block Implements)
open TryLoop (Loop Next carry discharge)
variable {S V : Type} {s t : S} {r : TryFlow.Result V} {pre : Bool} {v : V} {n fuel : Nat}

open Flow.LinearRecurrence (resume)
variable {a : Actions S V} {m : Loop S V}

abbrev Execution (a : Actions S V) (n : Nat) (pre : Bool) (v : V) (s : S)
    (out : TryFlow.Outcome S V) :=
  Flow.LinearRecurrence.Trace (tick a) (resume (.inr (pre,v))) s n out.1 out.2

theorem lift {out : TryFlow.Outcome S V} (model : Models a m)
    (h : TryLoop.Trace m n pre v s out) :
    Flow.LinearRecurrence.Path (tick a) (.inr (pre,v)) s n out.1 out.2 := by
  induction h with
  | done final =>
    exact .next (trace_iff.mp ((tick_iff model).mpr final)) .done
  | more next _ ih =>
    exact .next (trace_iff.mp ((tick_iff model).mpr next)) ih

theorem project (model : Models a m) (h : Flow.LinearRecurrence.Path (tick a) (.inr (pre,v)) s n r t) :
    TryLoop.Trace m n pre v s (r,t) := by
  induction n generalizing s v pre with
  | zero => cases h
  | succ n ih =>
    cases h with
    | @next _ _ decision u _ _ _ hit tail =>
      rw [tick_eq model] at hit
      cases first : m.step pre v s with
      | none => rw [first] at hit; cases hit
      | some step =>
        rw [first,Option.map_some,Option.some.injEq] at hit
        cases step with
        | done out =>
          obtain ⟨e,z⟩ := out
          cases hit
          cases tail
          exact .done (TryLoop.step_iff.mp first)
        | more x z =>
          cases hit
          exact .more (TryLoop.step_iff.mp first) (ih tail)

theorem execution_iff (model : Models a m) :
    Execution a n pre v s (r,t) ↔ TryLoop.Trace m n pre v s (r,t) := by
  rw [Execution,Flow.LinearRecurrence.resume_iff]
  exact ⟨project model,lift model⟩

def pump (a : Actions S V) (fuel : Nat) (pre : Bool) (v : V) : Block S V :=
  ClassicForComposition.settle (tick a) fuel (.inr (pre,v))

theorem pump_iff : Trace (pump a fuel pre v) s r t ↔
    ∃ k, k ≤ fuel ∧ Execution a k pre v s (r,t) := by
  rw [pump,ClassicForComposition.settle_iff]
  exact exists_congr fun _ => and_congr_right fun _ => Flow.LinearRecurrence.resume_iff.symm

theorem pump_result (model : Models a m) :
    Trace (pump a fuel pre v) s r t ↔ m.run fuel pre v s = some (r,t) := by
  rw [pump_iff,TryLoop.run_iff]
  exact exists_congr fun _ => and_congr_right fun _ => execution_iff model

theorem pump_eq (model : Models a m) (fuel pre v s) :
    effect (pump a fuel pre v) s = m.run fuel pre v s := by
  cases eq : m.run fuel pre v s with
  | some pair =>
    obtain ⟨r,t⟩ := pair
    exact trace_iff.mp ((pump_result model).mpr eq)
  | none =>
    cases hit : effect (pump a fuel pre v) s with
    | none => rfl
    | some pair =>
      obtain ⟨r,t⟩ := pair
      have impossible := (pump_result model).mp (trace_iff.mpr hit)
      rw [eq] at impossible;cases impossible

theorem exact (model : Models a m) (ran : Execution a n pre v s (r,t)) (fuel : Nat) :
    effect (pump a fuel pre v) s = if n ≤ fuel then some (r,t) else none := by
  rw [pump_eq model,((execution_iff model).mp ran).exact]

end JsProof.Test262.TryLoopComposition
