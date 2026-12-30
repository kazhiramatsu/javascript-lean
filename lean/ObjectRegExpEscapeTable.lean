import RegExpPropertyBlocks
import ObjectRegExpCanonical

/-! Case-sensitive digit, whitespace and word character classes.
Lookup trees accelerate inclusive interval checking. The search below
agrees with disjunction of all intervals with sorted lower endpoints. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Objects.EscapedClasses
open Values (Text)
open JsProof.RegExp.Property (Packed Block Atom text)
open RegExpFold (Alphabet)
open JsProof.Test262.Unicode (Ranges)


inductive Kind where
  | digit | space | word
  deriving Repr, Lean.ToExpr, DecidableEq

abbrev Spans := List (Nat × Nat)

def Kind.segments : Kind → Spans
  | .digit => [(48,57)]
  | .space => [(9,13),(32,32),(160,160),(0x1680,0x1680),(0x2000,0x200a),
      (0x2028,0x2029),(0x202f,0x202f),(0x205f,0x205f),(0x3000,0x3000),(0xfeff,0xfeff)]
  | .word => [(48,57),(65,90),(95,95),(97,122)]

def tree : Spans → Ranges
  | [] => .empty
  | (lo,hi)::xs => .node lo hi .empty (tree xs)

def covered (n : Nat) : Spans → Bool
  | [] => false
  | (lo,hi)::xs => decide (lo ≤ n ∧ n ≤ hi) || covered n xs

def lower (n : Nat) : Spans → Bool
  | [] => true
  | (lo,_)::xs => decide (n ≤ lo) && lower n xs

def ordered : Spans → Bool
  | [] => true
  | (lo,_)::xs => lower lo xs && ordered xs

theorem excludes_below (xs : Spans) (yes : lower lo xs = true) (small : n < lo) :
    covered n xs = false := by
  induction xs with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨l,r⟩ := pair
    obtain ⟨ok,more⟩ := Bool.and_eq_true_iff.mp yes
    have lt := Nat.lt_of_lt_of_le small (of_decide_eq_true ok)
    have no : ¬ (l ≤ n ∧ n ≤ r) := fun h => Nat.not_le_of_lt lt h.1
    rw [covered,decide_eq_false no,ih more]; rfl

theorem contains_covered (xs : Spans) (ok : ordered xs = true) (n : Nat) :
    (tree xs).contains n = covered n xs := by
  induction xs with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨l,r⟩ := pair
    obtain ⟨bound,more⟩ := Bool.and_eq_true_iff.mp ok
    rw [tree,Ranges.contains,covered]
    by_cases small : n < l
    · have no : ¬ (l ≤ n ∧ n ≤ r) := fun h => Nat.not_le_of_lt small h.1
      rw [ite_eq_left small,decide_eq_false no,excludes_below tail bound small]; rfl
    · rw [ite_eq_right small]
      by_cases large : r < n
      · have no : ¬ (l ≤ n ∧ n ≤ r) := fun h => Nat.not_le_of_lt large h.2
        rw [ite_eq_left large,decide_eq_false no,ih more]; rfl
      · have yes : l ≤ n ∧ n ≤ r := ⟨Nat.le_of_not_gt small,Nat.le_of_not_gt large⟩
        rw [ite_eq_right large,decide_eq_true yes]; rfl

def Kind.table (k : Kind) := tree k.segments

theorem Kind.lookup (k : Kind) (n : Nat) : k.table.contains n = covered n k.segments :=
  contains_covered _ (by cases k <;> decide) n

end JsProof.Objects.EscapedClasses
