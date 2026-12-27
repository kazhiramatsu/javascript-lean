import Test262ForOfResizeIteration

/-!
The single-attempt witness controls both abrupt completion and
a successful element read. A cursor at or beyond the length cannot
mask an out-of-bounds view.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Resize
open JsProof.Objects.DataViews (Bytes)
open JsProof.Objects.TypedArrays (Element Fixed SetRead Witness View)
open JsProof.Objects.Resizable (Block)
open TypedArrayResize (format)
open JsProof.Objects.TypedArrays (bytes_in_bounds live_iff live_length out_of_bounds)

variable {p : Scenario} {e : Element} {s t : State} {n x : Nat}

theorem failed_iff : s.bound p e = none ↔
    (p.record e s.bytes).outOfBounds = true := by
  refine ⟨?_,fun out => (out_of_bounds out).1⟩
  intro bad
  cases eq : (p.record e s.bytes).outOfBounds with
  | true => rfl
  | false =>
    have fits := live_iff.mp eq
    have valid := live_length (i := 2) fits
    change s.bound p e = some _ at valid
    rw [bad] at valid
    cases valid

theorem room (read : s.bound p e = some n) (lt : s.index < n) :
    (p.offset+s.index+1)*e.bytes ≤ s.bytes := by
  have inBounds : (p.record e s.bytes).outOfBounds = false := by
    cases eq : (p.record e s.bytes).outOfBounds with
    | false => rfl
    | true =>
      have bad := failed_iff.mpr eq
      rw [read] at bad
      cases bad
  have span := bytes_in_bounds (i := 2) (live_iff.mp inBounds)
  change p.offset*e.bytes + (s.bound p e).getD 0*e.bytes ≤ s.bytes at span
  rw [read] at span
  rw [Nat.add_assoc,Nat.add_mul]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _) span

theorem item {v} (ok : pull p e s = (.item v,t)) :
    ∃ size, s.bound p e = some size ∧ s.index < size ∧
      v = .num (s.current p) ∧ t = s := by
  rw [pull] at ok
  cases seen : s.bound p e with
  | none => rw [seen] at ok; cases ok
  | some n =>
    rw [seen] at ok
    dsimp only at ok
    by_cases lt : s.index < n
    · rw [ite_eq_left lt] at ok
      cases ok
      exact ⟨n,rfl,lt,rfl,rfl⟩
    · rw [ite_eq_right lt] at ok; cases ok

theorem exhausted (ok : pull p e s = (.done,t)) :
    ∃ size, s.bound p e = some size ∧ size ≤ s.index ∧ t = s := by
  rw [pull] at ok
  cases seen : s.bound p e with
  | none => rw [seen] at ok; cases ok
  | some n =>
    rw [seen] at ok
    dsimp only at ok
    by_cases lt : s.index < n
    · rw [ite_eq_left lt] at ok; cases ok
    · rw [ite_eq_right lt] at ok
      cases ok
      exact ⟨n,rfl,Nat.le_of_not_lt lt,rfl⟩

theorem invalid (ok : pull p e s = (.failed .typeError,t)) :
    (p.record e s.bytes).outOfBounds = true ∧ t = s := by
  rw [pull] at ok
  cases seen : s.bound p e with
  | none =>
    rw [seen] at ok
    cases ok
    exact ⟨failed_iff.mp seen,rfl⟩
  | some n =>
    rw [seen] at ok
    dsimp only at ok
    by_cases lt : s.index < n
    · rw [ite_eq_left lt] at ok; cases ok
    · rw [ite_eq_right lt] at ok; cases ok

end JsProof.Test262.ForOf.Resize
