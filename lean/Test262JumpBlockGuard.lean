import Test262JumpBlockBody
import Test262ForInEvalSearch

/-!
The source guard is intentionally weak. Preserve its exact short-circuit order, then separately demand agreement at every declared counter, including those the guard never reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpBlock
open GeneratorMeta (num strict)
open Values (Number)
open ForInEval (both)

structure Trial where
  taken : Bool
  reads : List Name

/-- Equality binds more tightly than bitwise AND, which in turn binds more
tightly than logical AND. Values and reads are both observable. -/
def test (nested : Bool) (s w : Numbers) : Trial :=
  if s.x = w.x then ⟨false,[.x]⟩
  else if !nested then ⟨decide (s.y ≠ w.y),[.x,.y]⟩
  else if s.y = w.y then ⟨false,[.x,.y]⟩
  else ⟨both (decide (s.xx ≠ w.xx)) (decide (s.yy ≠ w.yy)),[.x,.y,.xx,.yy]⟩

theorem failure_iff {nested s w} : (test nested s w).taken = true ↔
    s.x ≠ w.x ∧ s.y ≠ w.y ∧ (nested = true → s.xx ≠ w.xx ∧ s.yy ≠ w.yy) := by
  unfold test
  by_cases x : s.x = w.x
  · rw [ite_eq_left x]
    exact ⟨fun h => (by cases h),fun h => False.elim (h.1 x)⟩
  rw [ite_eq_right x]
  cases nested with
  | false =>
    change decide (s.y ≠ w.y) = true ↔ _
    exact ⟨fun h => ⟨x,of_decide_eq_true h,by intro bad;cases bad⟩,fun h => decide_eq_true h.2.1⟩
  | true =>
    by_cases y : s.y = w.y
    · simp only [y,ne_eq,not_true_eq_false,ite_true,Bool.not_true,Bool.false_eq_true,ite_false,
        false_and,and_false]
    · simp only [y,ne_eq,not_false_eq_true,ite_false,Bool.not_true,Bool.false_eq_true,
        ForInEval.numeric,Bool.and_eq_true,decide_eq_true_eq,true_implies,true_and]
      exact ⟨fun h => ⟨x,h⟩,fun h => h.2⟩

theorem short {nested} {s w : Numbers} (ok : s.x = w.x) :
    test nested s w = ⟨false,[.x]⟩ := by
  rw [test,ite_eq_left ok]

theorem eager {s w : Numbers} (x : s.x ≠ w.x) (y : s.y ≠ w.y) :
    (test true s w).reads = [.x,.y,.xx,.yy] := by
  rw [test,ite_eq_right x,ite_eq_right y]
  rfl

/-- Only successful outcomes for the source if statement. The message
expression and exception construction are outside this success relation. -/
def conclude (nested : Bool) (w : Numbers) : Act := fun s =>
  let r := test nested s.data w
  if r.taken then none
  else some (.normal (some .undef),r.reads.foldl Store.inspect s)

def Numbers.fits (s : Numbers) : Bool :=
  decide (s.x ≤ 2^53) && (decide (s.y ≤ 2^53) &&
    (decide (s.xx ≤ 2^53) && decide (s.yy ≤ 2^53)))

theorem small {s : Numbers} (ok : s.fits = true) (k : Name) :
    s.read k ≤ 2^53 := by
  unfold Numbers.fits at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  cases k with
  | x => exact ok.1
  | y => exact ok.2.1
  | xx => exact ok.2.2.1
  | yy => exact ok.2.2.2

theorem matched {s w : Numbers} (ok : s.fits = true) (eq : s = w) :
    ∀ k, strict (num (s.read k)) (num (w.read k)) = true := by
  cases eq
  intro k
  exact JumpCatch.equal_iff (small ok k) (small ok k) |>.mpr rfl

theorem final_value {s : Store} {w : Numbers} (eq : s.data = w) (nested : Bool) :
    conclude nested w s = some (.normal (some .undef),s.inspect .x) := by
  rw [conclude,short (congrArg Numbers.x eq)]
  rfl

end JsProof.Test262.JumpBlock
