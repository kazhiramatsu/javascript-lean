import ObjectRegExpCompile
import RegExpProperty

/-! Verified compilation of a Unicode range table into a non-folding
RegExp character class. The range tree is an external input. Check its
intervals and branch ordering before flattening, then prove equality
for every code point, including isolated surrogate code points. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpTable
open JsProof.Test262.Unicode (Ranges)
open JsProof.RegExp.Property (Atom)
open RegExpCore (Member Class)

def bounded (low high : Nat) : Ranges → Bool
  | .empty => true
  | .node a b l r => decide (low ≤ a ∧ a ≤ b ∧ b < high) &&
      bounded low a l && bounded (b+1) high r

def flatten : Ranges → List Member
  | .empty => []
  | .node a b l r => .range a b :: (flatten l ++ flatten r)

def accepts (parts : List Member) (n : Nat) :=
  Class.accepts ⟨parts,false⟩ false n

theorem cons (p : Member) (ps : List Member) (n : Nat) :
    accepts (p::ps) n = (p.accepts n || accepts ps n) := by
  unfold accepts Class.accepts
  dsimp only
  rw [List.any_cons,Bool.false_and,Bool.or_false];rfl

theorem append (ps qs : List Member) (n : Nat) :
    accepts (ps ++ qs) n = (accepts ps n || accepts qs n) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.cons_append,cons,cons,ih,Bool.or_assoc]

theorem located (tree : Ranges) (ok : bounded low high tree = true)
    (hit : tree.contains n = true) : low ≤ n ∧ n < high := by
  induction tree generalizing low high with
  | empty => cases hit
  | node a b l r left right =>
    obtain ⟨pair,rt⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨order,lt⟩ := Bool.and_eq_true_iff.mp pair
    obtain ⟨lo,mid,hi⟩ := of_decide_eq_true order
    rw [Ranges.contains] at hit
    split at hit
    next below => exact ⟨(left lt hit).1,Nat.lt_trans below (Nat.lt_of_le_of_lt mid hi)⟩
    next above =>
      split at hit
      next after => exact ⟨Nat.le_trans lo (Nat.le_of_not_lt above),(right rt hit).2⟩
      next before => exact ⟨Nat.le_trans lo (Nat.le_of_not_lt above),
        Nat.lt_of_le_of_lt (Nat.le_of_not_lt before) hi⟩

theorem compile (tree : Ranges) (ok : bounded low high tree = true) (n : Nat) :
    accepts (flatten tree) n = tree.contains n := by
  induction tree generalizing low high with
  | empty => rfl
  | node a b l r left right =>
    obtain ⟨pair,rt⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨order,lt⟩ := Bool.and_eq_true_iff.mp pair
    have mid := (of_decide_eq_true order).2.1
    rw [flatten,cons,append,left lt,right rt,Member.accepts,Ranges.contains]
    split
    next below =>
      have miss : r.contains n = false := Bool.eq_false_iff.mpr fun hit =>
        Nat.not_lt_of_ge (Nat.le_trans mid (Nat.le_of_lt (located r rt hit).1)) below
      have out : ¬(a ≤ n ∧ n ≤ b) := fun h => Nat.not_le_of_gt below h.1
      rw [decide_eq_false out,miss,Bool.or_false,Bool.false_or]
    next above =>
      split
      next after =>
        have miss : l.contains n = false := Bool.eq_false_iff.mpr fun hit =>
          above (located l lt hit).2
        have out : ¬(a ≤ n ∧ n ≤ b) := fun h => Nat.not_le_of_gt after h.2
        rw [decide_eq_false out,miss,Bool.false_or,Bool.false_or]
      next before =>
        rw [decide_eq_true (And.intro (Nat.le_of_not_lt above) (Nat.le_of_not_lt before))]
        exact Bool.true_or _

def character (tree : Ranges) (invert : Bool) : Class := ⟨flatten tree,invert⟩

theorem exact_escape (ok : bounded 0 0x110000 tree = true) (valid : n < 0x110000) :
    (character tree invert).accepts false n = true ↔
      Atom.accepts ⟨tree,invert⟩ n := by
  have same := compile tree ok n
  cases invert with
  | false =>
    change accepts _ _ = true ↔ n < _ ∧ tree.contains n = true
    rw [same,and_iff_right valid]
  | true =>
    change (!accepts (flatten tree) n) = true ↔ n < _ ∧ tree.contains n = false
    rw [same,and_iff_right valid,Bool.not_eq_true']

end JsProof.Objects.RegExpTable
