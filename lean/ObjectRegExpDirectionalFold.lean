import ObjectRegExpDirectional

/-! Case-insensitive backreferences in the non-Unicode grammar.
Legacy Canonicalize never sends a non-ASCII unit into ASCII. On an
alphabet with at most one distinct non-ASCII unit, equality of
canonical values is determined without its particular uppercase form.
Only ASCII literals, ranges and digit/word escapes may use folding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

namespace JsProof.Objects.RegExpDirections
open Values (Text)
open RegExpCore (Cursor Matcher Continue Forward Before Repeat)
open RegExpContext (Modes Mark consume consume_iff)

open RegExpContext (canonical)

def repertoire (extra : Option Nat) (s : Text) :=
  s.all fun c => decide (c < 128 ∨ extra = some c)

def uniform (s : Text) := repertoire (s.find? fun c => decide (128 ≤ c)) s

theorem included (ok : repertoire extra s = true) (member : a ∈ s) :
    a < 128 ∨ extra = some a := by
  induction s with
  | nil => cases member
  | cons c tail ih =>
    obtain ⟨yes,more⟩ := Bool.and_eq_true_iff.mp ok
    cases member with
    | head => exact of_decide_eq_true yes
    | tail _ old => exact ih more old

structure Legacy (upper : Nat → Nat) : Prop where
  ascii : ∀ c, c < 128 → upper c = canonical true c
  stays : ∀ c, 128 ≤ c → 128 ≤ upper c

theorem canonical_small (lt : c < 128) : canonical true c < 128 := by
  rw [canonical]
  split
  · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) lt
  · exact lt

theorem canonical_large (hi : 128 ≤ c) : canonical true c = c := by
  rw [canonical]
  split
  next up =>
    have bounds := of_decide_eq_true (Bool.and_eq_true_iff.mp up).2
    exact False.elim (Nat.not_le_of_lt (show 122 < 128 by decide) (Nat.le_trans hi bounds.2))
  next => rfl

theorem separated (legacy : Legacy upper) (small : a < 128) (large : 128 ≤ b) :
    upper a ≠ upper b ∧ canonical true a ≠ canonical true b := by
  rw [legacy.ascii a small,canonical_large large]
  exact ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le (canonical_small small) (legacy.stays b large)),
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (canonical_small small) large)⟩

theorem canonical_exact (legacy : Legacy upper) (ok : uniform s = true)
    (ha : a ∈ s) (hb : b ∈ s) :
    upper a = upper b ↔ canonical true a = canonical true b := by
  by_cases x : a < 128
  · by_cases y : b < 128
    · rw [legacy.ascii _ x,legacy.ascii _ y]
    · have no := separated legacy x (Nat.le_of_not_gt y)
      exact ⟨fun h => (no.1 h).elim,fun h => (no.2 h).elim⟩
  · by_cases y : b < 128
    · have no := separated legacy y (Nat.le_of_not_gt x)
      exact ⟨fun h => (no.1 h.symm).elim,fun h => (no.2 h.symm).elim⟩
    · have same := Option.some.inj (((included ok ha).resolve_left x).symm.trans
        ((included ok hb).resolve_left y))
      cases same
      exact ⟨fun _ => rfl,fun _ => rfl⟩

def asciiClass : RegExpCore.Member → Bool
  | .atom (.literal n) => decide (n < 128)
  | .atom .wordChar | .atom .digit => true
  | .range l h => decide (l ≤ h ∧ h < 128)
  | .except p => asciiClass p
  | _ => false

def Term.foldable : Term → Bool
  | .one c => c.parts.all asciiClass
  | .group _ p | .look _ _ p | .times _ _ _ p => p.foldable
  | .seq p q | .alt p q => p.foldable && q.foldable
  | _ => true

end JsProof.Objects.RegExpDirections
