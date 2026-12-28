import Test262JumpLetInner

/-!
The inner block updates shared count but cannot replace x. A normal inner exit can be followed by a separate continue statement. A pending labelled transfer instead reaches the enclosing loop unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpLet
open GeneratorMeta (V num)
open TryFlow (Outcome Result)

def resume (op : Nested) (x : Frame) (out : Outcome Frame V) : Outcome Frame V :=
  let r := match op,out.1 with
    | .after,.normal slot => Result.next none slot
    | _,other => other
  (r,{x with total := out.2.total})

def Nested.action (op : Nested) : Action := fun s => do
  let x := s.bump 0
  let out ← (inner op).run 3 true .undef (initial x.total)
  pure (resume op x out)

theorem completes (op : Nested) (n : Nat) :
    (inner op).run 3 true .undef (initial n) = some (innerResult op n) :=
  TryLoop.run_iff.mpr ⟨ticks op,by cases op <;> decide,inner_trace op n⟩

theorem scope (op : Nested) (s : Frame) :
    op.action s = some (resume op (s.bump 0) (innerResult op s.total)) ∧
    (resume op (s.bump 0) (innerResult op s.total)).2.cell = (s.bump 0).cell ∧
    (resume op (s.bump 0) (innerResult op s.total)).2.total = s.total+2 := by
  constructor
  · unfold Nested.action
    dsimp only
    rw [completes]
    rfl
  · exact ⟨rfl,(local_count op s.total).1⟩

theorem nested (op : Nested) : Progress 2 op.labels op.action := by
  intro s prior
  have hit := (scope op s).1
  cases op with
  | after => exact ⟨.next none (some (num (s.total+1))),_,hit,rfl⟩
  | within => exact ⟨.normal (some (num (s.total+1))),_,hit,rfl⟩
  | outward => exact ⟨.next (some "outer") (some .undef),_,hit,rfl⟩

end JsProof.Test262.JumpLet
