import JPreservationBridgeOuter

/-!
The inner loop forwards a marked transfer, converting an empty value
to undefined. The outer do-while tests its condition only on continue.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Outer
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
open Statements (Component Grammar Law Linked)

theorem Nested.body_run (p : Nested) (s : Completions.State) :
    evaluate 1 2 (.block p.items) s = some (⟨kind p.transfer,output p.before⟩,s) := by
  have go : kind p.transfer ≠ .normal := by cases p.transfer <;> decide
  have last : Listed (evaluate 1 1) [.jump (kind p.transfer)] s ⟨kind p.transfer,none⟩ s :=
    .exit rfl go
  have start : Listed (evaluate 1 1) (values p.before ++ [.jump (kind p.transfer)]) s
      ⟨kind p.transfer,output p.before⟩ s :=
    Completions.Flow.appended (block_list p.before s) rfl last
  exact (Completions.Flow.cutShort start go (values p.after)).replay

theorem escaped (j : Jump) (v : Option Scalar) :
    Completions.Flow.stop ⟨kind j,v⟩ .undef = ⟨kind j,some (v.getD .undef)⟩ := by
  cases j <;> cases v <;> rfl

theorem Nested.inner_run (p : Nested) (s : Completions.State) :
    evaluate 1 3 p.inner s =
      some (⟨kind p.transfer,some p.component.modern⟩,s.emit (.test true)) := by
  let step : Completions.Flow.Loop :=
    ⟨.literal (.bool true),evaluate 1 2 (.block p.items),.none,[]⟩
  have called := Completions.Flow.abrupt_test (p := step) (s := s) (t := s)
    rfl (p.body_run (s.emit (.test true))) (by cases p.transfer <;> rfl) .undef
  rw [escaped] at called
  exact Completions.Flow.loop_iff (inner := evaluate 1 2) (setup := .none)
    (test := .literal (.bool true)) (advance := .none) (body := .block p.items)
    (rounds := 1) (s := s) |>.mpr ⟨s,1,rfl,.endAt called,Nat.le_refl _⟩

theorem Nested.named_run (p : Nested) (s : Completions.State) :
    evaluate 1 6 p.statement s = some (returned p.component.modern,Posted.logging s p.log) := by
  have list : Listed (evaluate 1 3) [p.inner] s ⟨kind p.transfer,some p.component.modern⟩
      (s.emit (.test true)) := .exit (p.inner_run s) (by change kind p.transfer ≠ .normal; cases p.transfer <;> decide)
  have run : evaluate 1 4 (.block [p.inner]) s =
      some (⟨kind p.transfer,some p.component.modern⟩,s.emit (.test true)) := list.replay
  change (do
    let (c,t) ← Completions.Flow.doOnce ["outer"] (evaluate 1 4 (.block [p.inner])) s
    pure (c.label "outer",t)) = _
  cases e : p.transfer with
  | stop =>
    have hit := Completions.Flow.once_exit (labels := ["outer"]) run (by rw [e]; rfl)
    rw [hit,escaped]
    rw [log,e]
    rfl
  | more =>
    have hit := Completions.Flow.once_resume (labels := ["outer"]) run (by rw [e]; rfl)
    rw [hit,log,e]
    have eq : (s.emit (.test true)).emit (.test false) =
        Posted.logging s [.test true,.test false] := by simp [Posted.logging,Completions.State.emit]
    rw [eq]
    rfl

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Outer
