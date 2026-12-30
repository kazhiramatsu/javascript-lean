import ObjectIntlSignLocale

/-!
ECMA-402 §16.5.5 groups of decimal digits. The primary width is three.
Secondary widths and minimum grouping digits are resolved locale data.
Splitting is right-to-left. Each group keeps the original digit order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.GroupDigits
open Values (Text)
open Sign (part Parts)

inductive Mode where
  | never | auto | always | min2
  deriving Repr, Lean.ToExpr, DecidableEq

def enabled : Mode → Nat → Bool
  | .never,_ => false
  | .min2,n => decide (5 ≤ n)
  | .auto,n | .always,n => decide (4 ≤ n)

def split (w : Nat) : Nat → Nat → Text → List Text
  | 0,_,xs => [xs]
  | fuel+1,k,xs =>
    if xs.length ≤ k then [xs] else
      let n := xs.length-k
      split w fuel w (xs.take n) ++ [xs.drop n]

inductive Blocks (w : Nat) : Nat → Text → List Text → Prop where
  | last {xs : Text} : xs.length ≤ k → Blocks w k xs [xs]
  | more {left right : Text} : 0 < left.length → right.length = k → Blocks w w left ps →
      Blocks w k (left ++ right) (ps ++ [right])

theorem Blocks.preserved {w k xs ps} (ok : Blocks w k xs ps) : ps.flatten = xs := by
  induction ok with
  | last => exact List.append_nil _
  | more _ _ _ ih => rw [List.flatten_append,ih,List.flatten_cons,List.flatten_nil,List.append_nil]

theorem blocks {w k fuel : Nat} {xs : Text} (width : 0 < w)
    (current : 0 < k) (enough : xs.length ≤ fuel) :
    Blocks w k xs (split w fuel k xs) := by
  induction fuel generalizing k xs with
  | zero => exact .last (Nat.le_trans enough (Nat.zero_le _))
  | succ fuel ih =>
    rw [split]
    split
    next small => exact .last small
    next long =>
      have lt := Nat.lt_of_not_ge long
      let n := xs.length-k
      have length : (xs.take n).length = n := by
        rw [List.length_take,Nat.min_eq_left (Nat.sub_le _ _)]
      have head : 0 < (xs.take n).length := length.symm ▸ Nat.sub_pos_of_lt lt
      have shorter : (xs.take n).length ≤ fuel := by
        rw [length]
        exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
          (Nat.sub_lt (Nat.lt_trans current lt) current) enough)
      have tail : (xs.drop n).length = k := by
        rw [List.length_drop]
        exact Nat.sub_sub_self (Nat.le_of_lt lt)
      have built := Blocks.more head tail (ih width shorter)
      rw [List.take_append_drop] at built
      exact built

def groups (m : Mode) (w : Nat) (xs : Text) :=
  if enabled m xs.length then split w xs.length 3 xs else [xs]

theorem digitOrder {w : Nat} (width : 0 < w) (m : Mode) (xs : Text) :
    (groups m w xs).flatten = xs := by
  rw [groups]
  split
  · exact (blocks width (by decide : 0 < 3) (Nat.le_refl xs.length)).preserved
  · exact List.append_nil _

def marked (separator : Text) : List Text → Parts
  | [] => []
  | [g] => [part "integer" g]
  | g::h::tail => part "integer" g :: part "group" separator :: marked separator (h::tail)

def numeral (m : Mode) (w : Nat) (separator dot : Text) (b : Round.Body) :=
  marked separator (groups m w b.whole) ++
    if b.fraction = [] then [] else [part "decimal" dot,part "fraction" b.fraction]

end JsProof.Objects.Intl.GroupDigits
