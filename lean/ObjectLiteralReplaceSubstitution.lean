import ObjectLiteralReplacePositions
import ObjectRegExpRender

/-! GetSubstitution on the fresh, capture-free match records of a
literal global regexp. Numeric and named references are deliberately
included. For instance, missing $1 must not consume the next digit or
trigger an object read. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralReplace
open Values (Text Number)
open RegExpCore (Pattern Code Hit initial Scanned)
open Strings
open Strings.Occurrence (At)
open Strings.Replacement (First Matches next)
open RegExpReplace (Material Piece digits pick digit numbered)

def record (q : Text) (i : Nat) : Material := ⟨q,i,[],.undef⟩

theorem absent (n : Nat) : numbered [] n = none := by cases n <;> rfl

theorem no_digits (d : Nat) (xs : Text) : digits [] d xs = (.fixed [36,d],xs) := by
  cases xs with
  | nil => rw [digits,absent];rfl
  | cons c cs =>
    rw [RegExpReplace.fallback_digit (absent _),absent]
    rfl

theorem numeric {d : Nat} (ok : RegExpReplace.digit d = true) (s q : Text) (i : Nat) :
    Replacement.reference s q i d = [36,d] := by
  have hd : 48 ≤ d ∧ d ≤ 57 := of_decide_eq_true ok
  have low (k : Nat) (lt : k < 48) := Nat.ne_of_gt (Nat.lt_of_lt_of_le lt hd.1)
  have high : d ≠ 96 := Nat.ne_of_lt (Nat.lt_of_le_of_lt hd.2 (by decide))
  rw [Replacement.reference,ite_eq_right (low 36 (by decide)),ite_eq_right high,
    ite_eq_right (low 38 (by decide)),ite_eq_right (low 39 (by decide))]

theorem pick_reference (s q : Text) (i c : Nat) (xs : Text) :
    pick s (record q i) none 36 (c::xs) =
      (.fixed (Replacement.reference s q i c),xs) := by
  unfold RegExpReplace.pick
  rw [ite_eq_left rfl]
  dsimp only
  split
  next ok => rw [numeric ok]; exact no_digits c xs
  · split
    next lt => subst c; rfl
    · rfl

variable {S : Type} {ops : RegExpExec.Ops S} {h : Heap S}
  {s q template data : Text} {i c : Nat}

theorem fixed_step {tail rest prefixValue : Text}
    (choice : pick s (record q i) none c tail = (.fixed prefixValue,rest))
    (after : RegExpReplace.Expands ops s (record q i) none rest h (.normal data,h)) :
    RegExpReplace.Expands ops s (record q i) none (c::tail) h
      (.normal (prefixValue ++ data),h) :=
  RegExpReplace.Expands.step (value := prefixValue) choice rfl after

theorem expand (ok : Replacement.Expands s q i template data) :
    RegExpReplace.Expands ops s (record q i) none template h (.normal data,h) := by
  induction ok with
  | endText => exact .done
  | trailing => exact fixed_step (rest := []) (prefixValue := [36]) (data := []) rfl .done
  | @unit c rest text no _ ih =>
    exact fixed_step (prefixValue := [c]) (by unfold RegExpReplace.pick;rw [ite_eq_right no]) ih
  | @pair c value rest out piece _ ih =>
    rw [← Replacement.reference_iff.mpr piece]
    exact fixed_step (pick_reference ..) ih

theorem substitute (ops : RegExpExec.Ops S) (h : Heap S) (s q template : Text) (i : Nat) :
    RegExpReplace.substitute ops s (record q i) none template h =
      some (.normal (Replacement.expand s q i template),h) :=
  RegExpReplace.substitute_iff.mpr (expand (Replacement.generates ..))

theorem replacement (ops : RegExpExec.Ops S) (box : RegExpReplace.Boxer S)
    (h : Heap S) (s q template : Text) (i : Nat) :
    RegExpReplace.Replaced ops box s (record q i) h (.template template)
      (.normal (Replacement.expand s q i template),h) :=
  Outcome.Follows.normal RegExpReplace.Groups.absent (expand (Replacement.generates ..))

end JsProof.Objects.LiteralReplace
