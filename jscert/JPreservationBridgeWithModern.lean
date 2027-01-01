import JPreservationBridgeWithLegacy

/-! Modern WithStatement evaluates UpdateEmpty before the block
    containing that statement can propagate the earlier value. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.WithScopes
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}
open Posted (Jump)
open Statements (Component Grammar)
open JsProof.Test262.Completions.Flow (evaluation_grows)

theorem protected_result {x : Statement} {s t : Completions.State} {c : Completions.Completion}
    (evaluated : evaluate 1 2 x s = some (c,t)) :
    evaluate 1 3 (.withEmpty x) s = some (⟨c.kind,some c.asValue⟩,t) := by
  change Completions.Flow.protect (evaluate 1 2 x) s = _
  rw [Completions.Flow.protect,evaluated,← c.hasValue]
  rfl

theorem Breakout.inside (b : Breakout) (s : Completions.State) :
    evaluate 1 4 (.block b.items) s = some (⟨b.jump.kind,some b.current⟩,s) := by
  have go : b.jump.kind ≠ .normal := by cases b.jump <;> decide
  have stop : Listed (evaluate 1 3) [.withEmpty (b.jump.body b.inner)] s
      ⟨b.jump.kind,some b.current⟩ s := .exit (protected_result (b.jump.runs b.inner s)) go
  have head := (block_list b.front s).refine
    (evaluation_grows (by decide : 1 ≤ 3) (Nat.le_refl 1))
  have full := Completions.Flow.appended head rfl stop
  exact (Completions.Flow.cutShort full go (values b.tail)).replay

theorem Breakout.run (b : Breakout) (s : Completions.State) :
    evaluate 1 5 (.once [] (.block b.items)) s =
      some (returned b.current,Posted.logging s b.events) := by
  have body := b.inside s
  cases eq : b.jump <;> rw [eq] at body
  · have done := Completions.Flow.once_exit (labels := []) body rfl
    rw [Jump.kind,Completions.Flow.stop_unlabeled] at done
    simp only [events,eq,Posted.logging,List.append_nil]
    exact done
  · simp only [events,eq]
    exact Completions.Flow.once_resume (labels := []) body rfl

theorem Body.run (p : Body) (s : Completions.State) :
    evaluate 8 23 p.component.statement s =
      some (returned p.component.modern,Posted.logging s p.component.log) := by
  cases p with
  | plain a =>
    simp only [component,Posted.logging,List.append_nil]
    exact evaluation_grows (by decide : 3 ≤ 23) (by decide : 1 ≤ 8)
      _ _ _ _ (protected_result (block_run a s))
  | once b =>
    exact evaluation_grows (by decide : 5 ≤ 23) (by decide : 1 ≤ 8)
      _ _ _ _ (b.run s)

theorem Body.law (p : Body) (bridge : Projects (Execution.Derives cfg)) (strict : Bool) :
    Stateful.Law cfg strict p.component post := by
  obtain ⟨src,typed⟩ := p.raw bridge
  exact ⟨src,typed,p.info strict,p.effect initial (Global.entry_context strict) bridge,p.run⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.WithScopes
