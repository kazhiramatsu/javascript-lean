import ObjectRegExpWalk
import ObjectRegExpUnicode

/-! ECMA-262 (2025) §§22.2.2.4 and 22.2.2.7. The two anchors in
^.$ inspect the previous and following characters when multiline is
active. On a single unit or one surrogate pair, they select the same
successful cursors as the start and end anchors of RegExpCore. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpDot
open Values (Text)
open RegExpCore (Code Class Matcher character sequence initial scan)
open RegExpContext (Mark walk lineBreak)

def dot (allLines : Bool) : Class := ⟨[.atom (.dot allLines)],false⟩
def code (allLines : Bool) : Code :=
  ⟨.seq (.position false) (.seq (.one (dot allLines)) (.position true)),0,false,false,false⟩

def matcher (s : Text) (allLines multi : Bool) : Matcher :=
  sequence ((Mark.line false).matcher s multi)
    (sequence (character ((dot allLines).accepts false)) ((Mark.line true).matcher s multi))

theorem dot_exact (a : Bool) (u : Nat) :
    (dot a).accepts false u = (RegExpUnit.Atom.dot a).accept u := by
  change (((RegExpUnit.Atom.dot a).accept u || false) || false) = _
  rw [Bool.or_false,Bool.or_false]

theorem above (h : 8233 < c) : lineBreak (some c) = false := by
  have gt : ∀ n, n ≤ 8233 → c ≠ n := fun n less => Nat.ne_of_gt (Nat.lt_of_le_of_lt less h)
  have high : c ≠ 10 ∧ c ≠ 13 ∧ c ≠ 8232 ∧ c ≠ 8233 :=
    ⟨gt 10 (by decide),gt 13 (by decide),gt 8232 (by decide),gt 8233 (by decide)⟩
  change (!decide (c ≠ 10 ∧ c ≠ 13 ∧ c ≠ 8232 ∧ c ≠ 8233)) = false
  rw [decide_eq_true high];rfl

theorem last (s : Text) (allLines multi : Bool) (i : Nat) :
    matcher s allLines multi (initial i []) some = none := by
  rw [matcher,sequence,Mark.matcher];split <;> rfl

theorem one (c : Nat) (a m : Bool) :
    walk (matcher [c] a m) false 0 [c] = scan (code a) 0 [c] := by
  have hit : matcher [c] a m (initial 0 [c]) some = (code a).attempt 0 [c] := by
    change (if (dot a).accepts false c then some _ else none) =
      (if (dot a).accepts false c then some _ else none)
    rfl
  rw [walk,scan,hit]
  cases (code a).attempt 0 [c] with
  | some => rfl
  | none => change walk _ _ _ [] = _;rw [walk,last];rfl

theorem paired (pair : Text.SurrogatePair u v) (a m : Bool) :
    walk (matcher [u,v] a m) false 0 [u,v] = none := by
  have first := above (Nat.lt_of_lt_of_le (by decide : 8233 < 0xD800) pair.1)
  have second := above (Nat.lt_of_lt_of_le (by decide : 8233 < 0xDC00) pair.2.2.1)
  have miss : matcher [u,v] a m (initial 0 [u,v]) some = none := by
    change (if (dot a).accepts false u then
      if (m && lineBreak (some v)) = true then some _ else none else none) = none
    rw [second,Bool.and_false]
    split <;> rfl
  have again : matcher [u,v] a m (initial 1 [v]) some = none := by
    rw [matcher,sequence,Mark.matcher]
    have off : (Mark.line false).accept [u,v] m (initial 1 [v]) = false := by
      change (m && lineBreak (some u)) = false
      rw [first,Bool.and_false]
    rw [off];rfl
  rw [walk,miss]
  change walk _ _ _ [v] = none
  rw [walk,again]
  change walk _ _ _ [] = none
  rw [walk,last]

theorem long (u v : Nat) (a : Bool) :
    scan (code a) 0 [u,v] = none := by
  have miss : (code a).attempt 0 [u,v] = none := by
    change (if (dot a).accepts false u then none else none) = _
    split <;> rfl
  rw [scan,miss];rfl

end JsProof.Objects.RegExpDot
