import ObjectArraySortRanked
import Test262CompoundNumbers

/-!
A dense collection of plain, freshly allocated object literals.
Runs describe consecutive names, and one immutable grade applies to
every row within a run. Only digits and uppercase ASCII enter a name.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayRatings
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ArraySort.Ratings (Grade group buckets ranked stable_payload sortedRows entry stamp lookup
  address gradeOf identity_preserved unique_permutation)

inductive Width where
  | one | pair | triple
  deriving Repr, DecidableEq, Lean.ToExpr

def Width.capacity : Width → Nat
  | .one => 1
  | .pair => 100
  | .triple => 1000

def digit (n : Nat) := 48 + n % 10

def Width.suffix (w : Width) (i : Nat) : Text :=
  match w with
  | .one => []
  | .pair => [digit (i/10),digit i]
  | .triple => [digit (i/100),digit (i/10),digit i]

structure Row where
  nameHead : Nat
  rest : Text
  grade : Grade
  deriving Repr, DecidableEq, Lean.ToExpr

def Row.name (r : Row) := r.nameHead::r.rest

structure Block where
  nameHead : Nat
  width : Width
  start : Nat
  count : Nat
  grade : Grade
  deriving Repr, DecidableEq, Lean.ToExpr

def Block.ok (compact : Bool) (b : Block) :=
  decide (65 ≤ b.nameHead ∧ b.nameHead ≤ 90 ∧ 0 < b.count ∧
    b.start+b.count ≤ b.width.capacity ∧ (compact = true ∨ (b.width = .one ∧ b.count = 1)))

def Block.row (b : Block) (i : Nat) : Row := ⟨b.nameHead,b.width.suffix i,b.grade⟩

def Block.emit (b : Block) (i : Nat) : Nat → List Row
  | 0 => []
  | n+1 => b.row i :: b.emit (i+1) n

def Block.rows (b : Block) := b.emit b.start b.count

def expand : List Block → List Row
  | [] => []
  | b::bs => b.rows ++ expand bs

def size : List Block → Nat
  | [] => 0
  | b::bs => b.count + size bs

theorem digit_bounds (n : Nat) : 48 ≤ digit n ∧ digit n ≤ 57 :=
  ⟨Nat.le_add_right _ _,Nat.add_le_add_left (Nat.le_of_lt_succ (Nat.mod_lt n (by decide))) 48⟩

theorem only_digits (w : Width) (n : Nat) (c : Nat) (inside : c ∈ w.suffix n) :
    48 ≤ c ∧ c ≤ 57 := by
  cases w with
  | one => cases inside
  | pair =>
    rcases List.mem_cons.mp inside with rfl | rest
    · exact digit_bounds _
    · rcases List.mem_cons.mp rest with rfl | missing
      · exact digit_bounds _
      · cases missing
  | triple =>
    rcases List.mem_cons.mp inside with rfl | rest
    · exact digit_bounds _
    · rcases List.mem_cons.mp rest with rfl | tail
      · exact digit_bounds _
      · rcases List.mem_cons.mp tail with rfl | missing
        · exact digit_bounds _
        · cases missing

theorem emitted (b : Block) (i n : Nat) : (b.emit i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [Block.emit,List.length_cons,ih]

theorem count_rows (xs : List Block) : (expand xs).length = size xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih => rw [expand,size,List.length_append,ih,Block.rows,emitted]

theorem names {xs : List Block} {compact : Bool} (ok : xs.all (Block.ok compact) = true)
    {r : Row} (member : r ∈ expand xs) :
    65 ≤ r.nameHead ∧ r.nameHead ≤ 90 ∧ ∀ c ∈ r.rest, 48 ≤ c ∧ c ≤ 57 := by
  induction xs with
  | nil => cases member
  | cons b bs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [expand] at member
    rcases List.mem_append.mp member with first | tail
    · have of_block {n i} (m : r ∈ b.emit i n) : ∃ j, r = b.row j := by
        induction n generalizing i with
        | zero => cases m
        | succ n more =>
          rw [Block.emit] at m
          rcases List.mem_cons.mp m with eq | t
          · exact ⟨i,eq⟩
          · exact more t
      obtain ⟨j,rfl⟩ := of_block first
      have valid := of_decide_eq_true ok.1
      exact ⟨valid.1,valid.2.1,only_digits b.width j⟩
    · exact ih ok.2 tail

-- The comparator returns b.rating - a.rating, always exactly representable.
set_option exponentiation.threshold 4096 in
theorem subtraction (a b : Grade) :
    Compound.ArithmeticNumber.sum (.ofNat b.rating) (Number.ofNat a.rating).negate =
      some (.ofInt (Int.ofNat b.rating - Int.ofNat a.rating)) ∧
    ArraySort.le a.key b.key = decide ((Int.ofNat b.rating - Int.ofNat a.rating) ≤ 0) := by
  cases a <;> cases b <;> decide +kernel
end JsProof.Test262.ArrayRatings
