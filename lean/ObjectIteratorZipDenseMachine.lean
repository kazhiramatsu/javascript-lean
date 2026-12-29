import ObjectIteratorZipDenseArray

/-!
A next-only state machine for the dense fragment. The index is a
continuation position. Once it reaches the boundary, a successful or
throwing completion retires the joint iterator. This boundary and
all previous answers hold for arbitrary column lengths and widths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Zip
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

namespace Dense

inductive State where
  | ready (position : Nat)
  | finished

def ask (mode : Mode) (xs : List Column) : State → Step × State
  | .finished => (⟨.done,[]⟩,.finished)
  | .ready i =>
    let answer := step mode i xs
    match answer.verdict with
    | .row _ => (answer,.ready (i+1))
    | .done | .mismatch => (answer,.finished)

def after (mode : Mode) (xs : List Column) : Nat → State
  | 0 => .ready 0
  | n+1 => (ask mode xs (after mode xs n)).2

def rounds (mode : Mode) (xs : List Column) :=
  if mode = .longest then maximum xs else minimum xs

def ending (mode : Mode) (xs : List Column) : Verdict :=
  if mode = .strict ∧ minimum xs ≠ maximum xs then .mismatch else .done

theorem emits {mode xs i} (early : i < rounds mode xs) :
    (step mode i xs).verdict = .row (xs.map (read i)) := by
  rw [rounds] at early
  split at early
  next h => cases h; exact padded_below early
  · exact row_below mode early

theorem terminal (mode : Mode) (xs : List Column) :
    (step mode (rounds mode xs) xs).verdict = ending mode xs := by
  cases mode with
  | shortest => exact shortest_end _
  | longest => exact at_end _ (Nat.le_refl _)
  | strict =>
    change (step .strict (minimum xs) xs).verdict = _
    rw [strict_end,ending]
    by_cases yes : minimum xs = maximum xs
    · rw [ite_eq_left yes,ite_eq_right (fun h => h.2 yes)]
    · rw [ite_eq_right yes,ite_eq_left ⟨rfl,yes⟩]

theorem position {mode xs i} (within : i ≤ rounds mode xs) :
    after mode xs i = .ready i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have early : i < rounds mode xs := within
    rw [after,ih (Nat.le_of_lt early),ask]
    dsimp only
    rw [emits early]

def request (mode : Mode) (xs : List Column) (i : Nat) :=
  ask mode xs (after mode xs i)

theorem advanced {mode xs i} (early : i < rounds mode xs) :
    (request mode xs i).1.verdict = .row (xs.map (read i)) ∧
      (request mode xs i).2 = .ready (i+1) := by
  rw [request,position (Nat.le_of_lt early),ask]
  dsimp only
  rw [emits early]
  exact ⟨emits early,rfl⟩

theorem completed (mode : Mode) (xs : List Column) :
    (request mode xs (rounds mode xs)).1.verdict = ending mode xs ∧
      (request mode xs (rounds mode xs)).2 = .finished := by
  rw [request,position (Nat.le_refl _),ask]
  dsimp only
  have ends := terminal mode xs
  rw [ends]
  unfold ending at ends ⊢
  split at ends <;> rename_i which
  · rw [ite_eq_left which];exact ⟨ends,rfl⟩
  · rw [ite_eq_right which];exact ⟨ends,rfl⟩

theorem remains_finished (mode : Mode) (xs : List Column) (n : Nat) :
    after mode xs (rounds mode xs + 1 + n) = .finished := by
  induction n with
  | zero => exact (completed mode xs).2
  | succ n ih =>
    rw [Nat.add_succ,after,ih]
    rfl

end Dense

end JsProof.Objects.Iteration.Zip
