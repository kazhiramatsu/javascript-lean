import Test262TypedSortAdjustSyntax
import ObjectTypedNatSchedule
import NumberOrder
import Test262Reflexivity

/-!
Use the actual relational operators on Number, or the order on BigInt.
The Number result always denotes one of the exact integers -1, 0, 1.
The stable numeric order is an explicit hypothesis of the grow diagnostic
because changing the backing block may modify observable view properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortAdjust
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResize.Read (nat width)
open KeyedTable.Read (take Reader Atom)
open ByteConversions (Column)
open TypedArrays.NatSort (scalar datum sign Agrees Sorted)
open TypedArrays.Order (Allowed Query)

def relation : V → V → Option Int
  | .primitive (.number x), .primitive (.number y) =>
      some (if x.lt y then -1 else if y.lt x then 1 else 0)
  | .primitive (.big x), .primitive (.big y) =>
      some (if x < y then -1 else if y < x then 1 else 0)
  | _,_ => none

def grade (x : Nat) := Int.ofNat x

theorem small {x : Nat} (inside : x ∈ source) : x < 11 := by
  have ok : source.all (fun x => decide (x < 11)) = true := by kernel_rfl
  rw [Values.checked_all] at ok
  exact of_decide_eq_true (ok x inside)

theorem agree (big : Bool) : Agrees big grade source relation := by
  intro x hx y hy
  cases big
  · have fx : x ≤ 2^53 := Nat.le_trans (Nat.le_of_lt (small hx)) (by decide)
    have fy : y ≤ 2^53 := Nat.le_trans (Nat.le_of_lt (small hy)) (by decide)
    change some (if (Number.ofNat x).lt (.ofNat y) then (-1 : Int) else
      if (Number.ofNat y).lt (.ofNat x) then 1 else 0) = some (sign (.ofNat x) (.ofNat y))
    have ofNat (a b : Nat) : Int.ofNat a < Int.ofNat b ↔ a < b := Int.ofNat_lt
    simp only [Number.natural_lt fx fy,Number.natural_lt fy fx,decide_eq_true_eq,
      sign,ofNat]
  · rfl

theorem sorted (big : Bool) : Sorted big grade source rising relation :=
  TypedArrays.NatSort.sorted (fun _ h => Nat.le_trans (Nat.le_of_lt (small h)) (by decide))
    (agree big)

def Queries (big : Bool) (qs : List Query) := Allowed (source.map (datum big)) qs

theorem possible (big : Bool) : ∃ qs, Queries big qs ∧ qs ≠ [] := by
  refine ⟨[(scalar big 10,scalar big 9)],?_,by intro h;cases h⟩
  intro q present
  cases present with
  | head => exact ⟨.head _,.tail _ (.head _)⟩
  | tail _ missing => cases missing

def Exact (v : Int) := v = -1 ∨ v = 0 ∨ v = 1

theorem answer {big : Bool} {q : Query} {qs : List Query}
    (allowed : Queries big (q::qs)) :
    ∃ i, Exact i ∧ relation q.1 q.2 = some i := by
  obtain ⟨a,b⟩ := allowed q (.head _)
  obtain ⟨x,hx,left⟩ := TypedArrays.NatSort.in_list a
  obtain ⟨y,hy,right⟩ := TypedArrays.NatSort.in_list b
  rw [left,right]
  refine ⟨_,?_,agree big x hx y hy⟩
  rw [sign]
  split
  · exact .inl rfl
  split
  · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)
end JsProof.Test262.TypedSortAdjust
