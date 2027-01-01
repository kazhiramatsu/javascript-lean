import JPreservationBridgePostSyntax

/-!
Modern semantics fill an empty transfer *at* the if. That payload
prevents an earlier statement's value from filling the same slot
again. A direct transfer instead inherits the body prefix.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Posted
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
open JsProof.Test262.Completions.Flow (evaluation_grows appended)

theorem Jump.runs (j : Jump) (a : Arm) (s : Completions.State) :
    evaluate 1 2 (j.body a) s = some (⟨j.kind,output a⟩,s) := by
  have tail : Listed (evaluate 1 1) [.jump j.kind] s ⟨j.kind,none⟩ s :=
    .exit rfl (by cases j <;> decide)
  exact (appended (block_list a s) rfl tail).replay

def logging (s : Completions.State) (events : List Event) := {s with log := s.log ++ events}

theorem Transfer.runs (p : Transfer) (s : Completions.State) :
    evaluate 1 3 p.statement s = some (⟨p.jump.kind,p.modern⟩,logging s p.events) := by
  cases p with
  | direct j => simp [logging,events]; rfl
  | conditional side xs j =>
    cases side with
    | positive alt =>
      exact Completions.Flow.branch (test := .literal (.bool true)) (b := true)
        (yes := evaluate 1 2 (j.body xs))
        (no := evaluate 1 2 ((alt.map statements).getD .blank))
        (s := s) (t := s) rfl (j.runs xs (s.emit (.choose true)))
    | negative other =>
      exact Completions.Flow.branch (test := .literal (.bool false)) (b := false)
        (yes := evaluate 1 2 (statements other)) (no := evaluate 1 2 (j.body xs))
        (s := s) (t := s) rfl (j.runs xs (s.emit (.choose false)))

theorem Body.runs (p : Body) (s : Completions.State) :
    evaluate 1 4 (.block p.items) s = some (⟨p.kind,p.modern⟩,logging s p.events) := by
  cases p with
  | normal xs =>
    have grow := evaluation_grows (by decide : 1 ≤ 3) (Nat.le_refl 1)
    have eq : logging s (Body.normal xs).events = s := by simp [logging,events]
    rw [eq]
    exact ((block_list xs s).refine grow).replay
  | interrupt a j b =>
    have go : j.jump.kind ≠ .normal := by cases j.jump <;> decide
    have stop : Listed (evaluate 1 3) [j.statement] s ⟨j.jump.kind,j.modern⟩
        (logging s j.events) := .exit (j.runs s) go
    have head := (block_list a s).refine (evaluation_grows (by decide : 1 ≤ 3) (Nat.le_refl 1))
    have carry : Completions.append ⟨.normal,output a⟩ ⟨j.jump.kind,j.modern⟩ =
        ⟨j.jump.kind,j.modern.or (output a)⟩ := by cases j.modern <;> rfl
    have full := appended head rfl stop
    rw [carry] at full
    exact (Completions.Flow.cutShort full go (values b)).replay

theorem Body.exits (p : Body) : p.kind = .normal ∨ p.kind = .stop none ∨ p.kind = .next none := by
  cases p with
  | normal => exact .inl rfl
  | interrupt a j b =>
    simp only [kind]
    cases j.jump
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

theorem Body.once (p : Body) (s : Completions.State) :
    evaluate 1 5 (.once [] (.block p.items)) s =
      some (returned (p.modern.getD .undef),logging s p.done) := by
  have body := p.runs s
  have logged : (logging s p.events).emit (.test false) = logging s (p.events ++ [.test false]) := by
    simp [logging,Completions.State.emit]
  rcases p.exits with e | e | e
  · rw [e] at body
    simp only [done,e,reduceCtorEq,ite_false]
    rw [← logged]
    exact Completions.Flow.once_resume (labels := []) body rfl
  · rw [e] at body
    simp only [done,e,ite_true,List.append_nil]
    have exit := Completions.Flow.once_exit (labels := []) body rfl
    rw [Completions.Flow.stop_unlabeled] at exit
    exact exit
  · rw [e] at body
    simp only [done,e,reduceCtorEq,ite_false]
    rw [← logged]
    exact Completions.Flow.once_resume (labels := []) body rfl

theorem Trial.runs (p : Trial) (s : Completions.State) :
    p.flow.run 6 1 s = some (returned p.modern,p.after s) := by
  have endStep : Listed (evaluate 1 5) [.once [] (.block p.body.items)] s
      (returned p.modern) (p.after s) := by
    rw [← Completions.append_empty (returned _)]
    exact .step (p.body.once s) rfl .done
  have first := (block_list p.prior s).refine (evaluation_grows (by decide : 1 ≤ 5) (Nat.le_refl 1))
  exact Completions.Flow.script_iff.mpr ⟨s,s,rfl,rfl,(appended first rfl endStep).replay⟩

theorem Trial.modern_result (p : Trial) {d r : Nat}
    {s t : Completions.State} {c : Completions.Completion}
    (run : p.flow.run d r s = some (c,t)) : c = returned p.modern ∧ t = p.after s := by
  have more := p.flow.grows (Nat.le_max_left d 6) (Nat.le_max_left r 1) _ _ _ run
  have lock := p.flow.grows (Nat.le_max_right d 6) (Nat.le_max_right r 1) _ _ _ (p.runs s)
  exact Prod.mk.inj (Option.some.inj (more.symm.trans lock))

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Posted
