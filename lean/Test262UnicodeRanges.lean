/-!
Closed intervals of Unicode scalar values. Looking up a whole span at once
keeps long runs of consecutive identifiers small. The soundness proof has
no precondition on the order or shape of the tree.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Unicode

inductive Ranges where
  | empty
  | node (lo hi : Nat) (left right : Ranges)

namespace Ranges

def contains : Ranges → Nat → Bool
  | .empty, _ => false
  | .node a b l r, n =>
    if n < a then l.contains n else if b < n then r.contains n else true

/-- A sufficient test. Even if a table were partitioned into two adjacent
    spans, a certificate could simply supply one witness for each. -/
def covers : Ranges → Nat → Nat → Bool
  | .empty, _, _ => false
  | .node a b l r, i, j =>
    if j < a then l.covers i j else if b < i then decide (a ≤ i) && r.covers i j
    else decide (a ≤ i ∧ j ≤ b)

theorem covers_sound {rs : Ranges} {i n j : Nat} (ok : rs.covers i j = true)
    (lo : i ≤ n) (hi : n ≤ j) : rs.contains n = true := by
  induction rs with
  | empty => contradiction
  | node a b l r left right =>
    rw [covers] at ok
    rw [contains]
    split at ok
    · next h =>
        rw [ite_eq_left (Nat.lt_of_le_of_lt hi h)]
        exact left ok
    · next _ =>
        split at ok
        · next k =>
            have lt := Nat.lt_of_lt_of_le k lo
            have ⟨a_le, rec⟩ := Bool.and_eq_true_iff.mp ok
            rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (of_decide_eq_true a_le) lo)), ite_eq_left lt]
            exact right rec
        · have good := of_decide_eq_true ok
          rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans good.1 lo)),
              ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans hi good.2))]

end Ranges
end JsProof.Test262.Unicode
