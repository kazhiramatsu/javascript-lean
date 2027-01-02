import FlowClassStringSplitFields
import ObjectStringReplace

/-! Scan the original subject. A zero-width match advances the search
    by one UTF-16 code unit, independently of the next output cursor.
    The first-only operation never requests a second match. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TextReplacement
open Objects.Strings
open Objects.Strings.Replacement
open Linear (Code machine effect sequence)
open Values (Text)
variable {W : Type}

def collect (m : Mode) (s q : Text) (start : Nat) : Nat → Code W (List Nat)
  | 0 => .done []
  | n+1 => .read fun _ =>
    match Occurrence.first s q start with
    | none => .done []
    | some i =>
      match m with
      | .once => .done [i]
      | .all => (collect .all s q (Replacement.next q i) n).bind fun is => .done (i::is)

theorem collect_effect (m s q start n) (h : W) :
    effect (collect m s q start n) h = some (scan s q m start n,h) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [collect,effect,scan]
    cases Occurrence.first s q start with
    | none => rfl
    | some i =>
      cases m with
      | once => rfl
      | all =>
        dsimp only
        rw [sequence,ih]
        rfl

def findAll (m : Mode) (s q : Text) : Code W (List Nat) :=
  collect m s q 0 (s.length + 1)

theorem indices (m s q) (h : W) :
    effect (findAll m s q) h = some (positions m s q,h) :=
  collect_effect ..

theorem found {m s q is} {h t : W} (ran : Runs machine (findAll m s q) h is t) :
    Matches s q m 0 is ∧ t = h := by
  rw [Linear.runs_iff,indices] at ran
  cases ran
  exact ⟨correct ..,rfl⟩

end JsProof.Flow.TextReplacement
