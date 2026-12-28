import Test262Sort
import Test262FunctionReturn

/-!
The source callback executes two ordered Number comparisons and a same-type abstract equality check, falling through only outside the admitted domain. Order by negative rank for all non-NaN Numbers, including both zeros and infinities. The comparator's magnitude need not be the difference between the two operands.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallbackOrder
open Objects
open GeneratorMeta (V num key fn ascii unpack repack)
open FunctionReturn (Frame enter)
open Values (Number Text)
open SortScripts (Realm State)
open Objects.ArraySort (Keyer SortKey le)

/-- The three explicitly returned values. The callback is not subtraction. -/
inductive Sign where
  | neg | zero | pos

def Sign.value : Sign → Number
  | .neg => .ofInt (-1)
  | .zero => .ofInt 0
  | .pos => .ofInt 1

def branch (x y : Number) : Option Sign :=
  if x.gt y then some .neg else
  if x.lt y then some .pos else
  if x.strictEqual y then some .zero else none

def descending : Keyer
  | .primitive (.number x) =>
    if x = .nan then none else some (.numeric (-x.rank))
  | _ => none

def body (f : Frame) : Option Sign := do
  let .primitive (.number x) ← f.get "x" | none
  let .primitive (.number y) ← f.get "y" | none
  branch x y

def compare (strict : Bool) (x y : V) : Option Sign :=
  body (enter strict ["x","y"] [x,y])

theorem arguments (strict : Bool) (x y : Number) :
    compare strict (.primitive (.number x)) (.primitive (.number y)) = branch x y := by
  cases strict <;> rfl

theorem key_input {x k} (ok : descending x = some k) :
    ∃ n, x = .primitive (.number n) ∧ n ≠ .nan ∧ k = .numeric (-n.rank) := by
  cases x with
  | object | symbol => cases ok
  | primitive d =>
    cases d with
    | number n =>
      rw [descending] at ok
      split at ok
      · cases ok
      · rename_i h; cases ok; exact ⟨n,rfl,h,rfl⟩
    | _ => cases ok

def Signs (a b : SortKey) (v : Sign) :=
  le a b = v.value.le (.ofInt 0) ∧ le b a = (Number.ofInt 0).le v.value

theorem below {x y : Number} (validX : x ≠ .nan) (validY : y ≠ .nan)
    (lt : x.rank < y.rank) :
    branch x y = some .pos ∧ branch y x = some .neg ∧
    Signs (.numeric (-x.rank)) (.numeric (-y.rank)) .pos ∧
    Signs (.numeric (-y.rank)) (.numeric (-x.rank)) .neg := by
  have left := (Number.lt_iff x y).mpr ⟨validX,validY,lt⟩
  have right := Number.lt_asymm left
  have smaller : le (.numeric (-y.rank)) (.numeric (-x.rank)) = true :=
    decide_eq_true (Int.neg_le_neg (Int.le_of_lt lt))
  have larger : le (.numeric (-x.rank)) (.numeric (-y.rank)) = false :=
    decide_eq_false (fun bad => Int.not_le_of_gt lt (Int.le_of_neg_le_neg bad))
  refine ⟨?_,?_,⟨larger,smaller⟩,⟨smaller,larger⟩⟩
  · rw [branch,Number.gt,right,left]; rfl
  · rw [branch,Number.gt,left]; rfl

theorem tied {x y : Number} (validX : x ≠ .nan) (validY : y ≠ .nan)
    (equal : x.rank = y.rank) :
    branch x y = some .zero ∧ Signs (.numeric (-x.rank)) (.numeric (-y.rank)) .zero := by
  have same := (Number.strictEqual_rank validX validY).mpr equal
  have a : x.lt y = false := by
    rw [← Bool.not_eq_true]
    intro less
    exact Bool.noConfusion (same.symm.trans ((Number.lt_iff_le_ne ..).mp less).2)
  have b : y.lt x = false := by
    rw [← Bool.not_eq_true]
    intro less
    have reversed := (Number.strictEqual_rank validY validX).mpr equal.symm
    exact Bool.noConfusion (reversed.symm.trans ((Number.lt_iff_le_ne ..).mp less).2)
  rw [branch,Number.gt,a,b,same,equal]
  exact ⟨rfl,ArraySort.reflexive _,ArraySort.reflexive _⟩

theorem sign {x y a b} (strict : Bool)
    (left : descending x = some a) (right : descending y = some b) :
    ∃ v, compare strict x y = some v ∧ Signs a b v := by
  obtain ⟨x,rfl,hx,rfl⟩ := key_input left
  obtain ⟨y,rfl,hy,rfl⟩ := key_input right
  rcases Int.lt_trichotomy x.rank y.rank with lt | eq | gt
  · obtain ⟨h,_,s,_⟩ := below hx hy lt
    exact ⟨_,(arguments strict x y).trans h,s⟩
  · obtain ⟨h,s⟩ := tied hx hy eq
    exact ⟨_,(arguments strict x y).trans h,s⟩
  · obtain ⟨_,h,_,s⟩ := below hy hx gt
    exact ⟨_,(arguments strict x y).trans h,s⟩

end JsProof.Test262.CallbackOrder
