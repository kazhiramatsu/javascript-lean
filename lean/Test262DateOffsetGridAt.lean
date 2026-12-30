import Test262DateOffsetGridSamples

/-! The indexed map is computed once. Both canonical and subsequent
visits refer to the same indexed timestamp. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.DateOffsetGrid
open Objects Dates
open Dates.OffsetQuery (zero millis Visit)
open Dates.VisitLoop (Action Exact Total Loop)

inductive Index {α : Type} : List α → Nat → α → Prop where
  | zero : Index (x::xs) 0 x
  | succ : Index xs i x → Index (y::xs) (i+1) x

theorem Index.member {α : Type} {xs : List α} {x : α} (h : Index xs i x) : x ∈ xs := by
  induction h with
  | zero => exact .head _
  | succ _ ih => exact .tail _ ih

theorem Index.map {α β : Type} {xs : List α} {x : α} (h : Index xs i x) (f : α → β) :
    Index (xs.map f) i (f x) := by
  induction h with
  | zero => exact .zero
  | succ _ ih => exact .succ ih

theorem Index.unique {α : Type} {xs : List α} {x y : α} (h : Index xs i x) (k : Index xs i y) :
    x = y := by
  induction h with
  | zero => cases k;rfl
  | succ _ ih => cases k with | succ prior => exact ih prior

def readAt : List Nat → Nat → Nat
  | [],_ => 0
  | x::_,0 => x
  | _::xs,i+1 => readAt xs i

theorem found {xs : List Nat} (hi : i < xs.length) : Index xs i (readAt xs i) := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => exact .zero
    | succ k => exact .succ (ih (Nat.lt_of_succ_lt_succ hi))

def timestamp := readAt timestamps
def offset (n : Nat) := (readUTC .offset (millis n)).getD .invalid
def canonical := timestamps.map offset

theorem selected (hi : i < size) :
    Index timestamps i (timestamp i) ∧ timestamp i ≤ largest ∧
    Index canonical i (offset (timestamp i)) ∧ offset (timestamp i) = zero := by
  have hit := found (xs:=timestamps) hi
  exact ⟨hit,all_timestamps _ hit.member,hit.map offset,rfl⟩

structure Compared (i : Nat) : Prop where
  available : Index timestamps i (timestamp i)
  measured : ReadUTC .offset (millis (timestamp i)) (offset (timestamp i))
  reference : Index canonical i zero
  same : (offset (timestamp i)).value = zero.value
  positive : zero.value = .primitive (.number .posZero)

theorem compared (hi : i < size) : Compared i := by
  obtain ⟨hit,_,reference,_⟩ := selected hi
  exact ⟨hit,.offset,reference,rfl,OffsetQuery.positive_zero.1⟩

theorem stable {i : Nat} {w t u v : World S}
    (fresh : Visit o (timestamp i) w x t) (later : Visit o' (timestamp i) u y v) :
    x = y ∧ x = zero := ⟨fresh.unique.1.trans later.unique.1.symm,fresh.unique.1⟩

end JsProof.Test262.DateOffsetGrid
