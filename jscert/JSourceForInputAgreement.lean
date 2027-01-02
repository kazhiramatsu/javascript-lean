import JSourceForInputStatement
import JSourceForInputBehavior

/-! Relate the two semantics at every visit and at any final outcome. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Concrete.Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {v : Flow.Val} {n : Nat}


variable {args : List Flow.Val} {jump : Bool}

theorem GuardInput.agree_result
    (bound : GuardInput.Bound cfg st cx (GuardInput.actual args)) (jump : Bool) (o : E .t_out) :
    let m := GuardInput.program jump
    Execution.Derives cfg (.stat st cx (GuardInput.statement jump) o) ↔
      Flow.Runs (system m) (call m "spin" args) (Flow.Module.initial m)
        (.ok .undef) (Flow.Module.initial m) ∧ o = ForLoop.Reference.consumed st := by
  intro m
  have call := GuardInput.runs_iff jump args (.ok .undef) (Flow.Module.initial m)
  rw [GuardInput.statement_iff bound]
  exact ⟨fun h => ⟨call.mpr ⟨h.1,rfl,rfl⟩,h.2⟩,fun h => ⟨(call.mp h.1).1,h.2⟩⟩

theorem GuardInput.agree_infinite
    (bound : GuardInput.Bound cfg st cx (GuardInput.actual args)) (jump : Bool) :
    Spin.Infinite cfg cx labels GuardInput.cond F.None_0 (ParsedFor.block jump)
      st F.resvalue_empty_0 ↔
    VM.Spins (expand (GuardInput.program jump)) (GuardInput.launch jump args) :=
  (GuardInput.loops_iff bound jump).trans (GuardInput.spins_iff jump args).symm

theorem GuardInput.visits (bound : GuardInput.Bound cfg st cx (GuardInput.actual args))
    (on : Flow.truth (GuardInput.actual args) = true) (jump : Bool) :
    ∃ stack : GuardInput.Stack Reply, ∀ k,
      Spin.Prefix cfg cx labels GuardInput.cond F.None_0 (ParsedFor.block jump)
        k st F.resvalue_empty_0 st F.resvalue_empty_0 ∧
      VM.Trace (expand (GuardInput.program jump)) (GuardInput.launch jump args)
        (GuardInput.testing jump args (ParsedFor.frames stack k)) := by
  obtain ⟨stack,entry,_⟩ := GuardInput.reaches jump args
  refine ⟨stack,?_⟩
  intro k
  induction k with
  | zero => exact ⟨.nil,entry⟩
  | succ k ih =>
    have turn := GuardInput.turn bound on jump
    have step := GuardInput.test_step jump args (ParsedFor.frames stack k)
    rw [on] at step
    exact ⟨ih.1.append (.cons turn .nil),
      ih.2.trans (.next step (GuardInput.back jump args _))⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.GuardInput.agree_result
#print axioms JsProof.JSCert.Source.GuardInput.agree_infinite
#print axioms JsProof.JSCert.Source.GuardInput.visits
