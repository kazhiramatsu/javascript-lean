import FlowJumpRouteLoop
import Test262JumpCatch

/-!
Try increments before deciding whether to return or throw. The handler
retains every caught payload. Returning discharges at the call site,
after any break target has crossed the labelled statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpCatchComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open GeneratorMeta (V num strict truth flag)
open Values (Number Text)
open JumpCatch (ticks Final)
abbrev World := JumpCatch.State
abbrev Script := JumpCatch.Program
variable {s t : World} {p : Script} {r : TryFlow.Result V} {n fuel : Nat}

def body (p : Script) : Block World V :=
  .read fun s =>
    let t := JumpCatch.bump s
    require (t.x ≤ 2^53) (.write t (if strict (num t.x) (num p.limit)
      then .done (.returned .undef) else .done (.thrown (num p.payload))))

theorem body_eq (p : Script) : Implements (body p) (JumpCatch.protectedBody p) := by
  intro s
  rw [body,effect,JumpCatch.protectedBody]
  dsimp only
  unfold Flow.Linear.require
  by_cases h : (JumpCatch.bump s).x ≤ 2^53
  · rw [ite_eq_left h,ite_eq_left h]
    cases strict (num (JumpCatch.bump s).x) (num p.limit) <;> rfl
  · rw [ite_eq_right h,ite_eq_right h]; rfl

def rescue (p : Script) (payload : V) : Block World V :=
  .read fun s => .write (JumpCatch.record s payload) (.done (JumpCatch.transfer p))

def iteration (p : Script) :=
  TryFlowComposition.protect .undef (body p) (some (rescue p)) none

theorem iteration_eq (p : Script) : Implements (iteration p) (JumpCatch.iteration p) := by
  have handles : TryFlowComposition.Handles (some (rescue p)) (some (JumpCatch.handler p)) :=
    fun _ _ => rfl
  exact TryFlowComposition.protect_eq (body_eq p) handles (f := none) (d := none) trivial .undef

def loop (p : Script) := JumpRoute.simple true (iteration p) ["FOR"]

theorem model (p : Script) : Models (loop p) (JumpCatch.machine p ["FOR"]) :=
  JumpRoute.simple_eq (iteration_eq p) true ["FOR"]

def completed (p : Script) (n : Nat) (s t : World) :=
  ∃ exit settled, Execution (loop p) n true .undef s (exit,t) ∧
    TryFlow.ClosedLabel "FOR" exit settled ∧ TryFlow.Discharged .undef settled (.ok .undef)

theorem completed_iff : completed p n s t ↔ JumpCatch.Call p n s t :=
  exists_congr fun _ => exists_congr fun _ => and_congr
    (TryLoopComposition.execution_iff (model p)) Iff.rfl

def invoke (p : Script) (fuel : Nat) :=
  ReturnFlowComposition.invoke .undef
    (JumpRoute.label "FOR" (JumpRoute.constant true (iteration p) fuel true .undef) [])

theorem invoke_eq (p : Script) (fuel : Nat) (s : World) :
    effect (invoke p fuel) s = JumpCatch.invoke p fuel s :=
  ReturnFlowComposition.invoke_eq
    (JumpRoute.label_run (iteration_eq p) true fuel true .undef "FOR" []) .undef s

theorem exact (hit : completed p n s t) (fuel : Nat) :
    effect (invoke p fuel) s = if n ≤ fuel then some (.ok .undef,t) else none := by
  rw [invoke_eq,(completed_iff.mp hit).exact]

end JsProof.Test262.JumpCatchComposition
