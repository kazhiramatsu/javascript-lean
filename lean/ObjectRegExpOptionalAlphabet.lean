import ObjectRegExpMeasuredMatcher
import ObjectRegExpEscapeMembership

/-! A negative shorthand class in a closed RegExp literal can be
compiled to the finite disjunction of matching symbols in the subject.
NUL is a valid fallback for all three classes. This is exact at every
position in the input, even when there are no matching symbols. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Objects.RegExpOptionalClass
open Values (Text)
open EscapedClasses renaming Kind → Shorthand
open RegExpTracks (State Matcher Continuation Reply choose)
open RegExpMeasured (Term compile)

def point (s : Text) (u : Bool) (i : Nat) :=
  if u then s.codePointAt i else s.unitAt i

theorem valid_index {s : Text} (hit : point s u i = some c) : i < s.length := by
  apply Nat.lt_of_not_ge
  intro far
  have missing : point s u i = none := by
    cases u with
    | true => exact Text.codePointAt_none.mpr far
    | false => exact Text.unitAt_none.mpr far
  rw [hit] at missing
  cases missing

def symbols (k : Shorthand) (s : Text) (u : Bool) : Nat → List Nat
  | 0 => []
  | i+1 =>
    let rest := symbols k s u i
    match point s u i with
    | none => rest
    | some c => if k.test c then rest else c::rest

def accepts (c : Nat) : List Nat → Bool
  | [] => decide (c = 0)
  | a::as => if c = a then true else accepts c as

theorem rejects {k : Shorthand} (yes : k.test c = true) (s : Text) (u : Bool) (n : Nat) :
    accepts c (symbols k s u n) = false := by
  induction n with
  | zero =>
    have ne : c ≠ 0 := by
      intro eq
      subst c
      cases k <;> cases yes
    exact decide_eq_false ne
  | succ n ih =>
    rw [symbols]
    dsimp only
    split
    · exact ih
    · split
      · exact ih
      · next a _ no =>
        have ne : c ≠ a := by
          intro eq
          subst a
          exact no yes
        rw [accepts,ite_eq_right ne,ih]

theorem includes {k : Shorthand} (no : k.test c = false) (hit : point s u i = some c)
    (lt : i < n) : accepts c (symbols k s u n) = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    rw [symbols]
    dsimp only
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with prior | last
    · have found := ih prior
      split
      · exact found
      · split
        · exact found
        · rw [accepts]
          split
          · rfl
          · exact found
    · subst n
      rw [hit]
      dsimp only
      rw [no,ite_eq_right Bool.false_ne_true,accepts,ite_eq_left rfl]

theorem exact_at (k : Shorthand) (hit : point s u i = some c) :
    accepts c (symbols k s u s.length) = !k.test c := by
  cases member : k.test c with
  | true => exact rejects member _ _ _
  | false => exact includes member hit (valid_index hit)

end JsProof.Objects.RegExpOptionalClass
