import ObjectResizableBuffer
import Test262DataViewConversions

/-! One fixed or length-tracking DataView over an ordinary mutable
resizable buffer. The two object identities are stable over every
resize. The existing fixed-view heap projection agrees at the receiver. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewResize
open Objects DataViews Resizable TypedArrayBrands

def bufferId := cutoff
def viewId := cutoff + 1
def receiver := Objects.Value.object viewId

structure Setup where
  initial : Nat
  maximum : Nat
  offset : Nat
  count : Option Nat
  deriving Repr, Lean.ToExpr

def Setup.slot (s : Setup) : Slot := ⟨bufferId,s.offset,s.count⟩

def Setup.slots (s : Setup) : DataViews.Slots :=
  fun id => if id = viewId then some s.slot else none

def Setup.block (s : Setup) : Block := ⟨s.initial,s.maximum,zeros⟩

def capacity (b : Block) : TypedArrays.Observe :=
  fun id => if id = bufferId then .live b.size else .detached

def Setup.endByte (s : Setup) := s.offset + s.count.getD 0

def Setup.valid (s : Setup) : Bool :=
  decide (s.endByte ≤ s.initial ∧ s.initial ≤ s.maximum ∧ s.maximum ≤ 4096)

theorem branded (s : Setup) (b : Block) :
    read s.slots receiver = some (viewId,s.slot) ∧
    capacity b s.slot.buffer = .live b.size ∧
    read s.slots (.object bufferId) = none := ⟨rfl,rfl,rfl⟩

def fixedHeap (b : Block) (offset count : Nat) :=
  (({} : Store).push (.buffer (.live b.size))).push (.dataView bufferId offset count)

theorem projected {s : Setup} {n : Nat} (fixed : s.count = some n) (b : Block) :
    let h := fixedHeap b s.offset n
    read (DataViewTable.slots h) receiver = read s.slots receiver ∧
    h.load bufferId = capacity b bufferId ∧ h.slots viewId = none := by
  refine ⟨?_,rfl,rfl⟩
  rw [(branded s b).1,Setup.slot,fixed]
  rfl

theorem slot_size (s : Setup) (n : Nat) (inside : s.endByte ≤ n) :
    s.slot.size viewId (.live n) = some (s.count.getD (n-s.offset)) := by
  rw [Setup.endByte] at inside
  cases len : s.count with
  | none =>
    rw [len] at inside
    exact tracking_size (v:=s.slot) len inside
  | some count =>
    rw [len] at inside
    exact fixed_size (v:=s.slot) len inside

theorem invalid_slot (s : Setup) (n : Nat) (short : n < s.endByte) :
    s.slot.size viewId (.live n) = none := by
  cases h : s.slot.size viewId (.live n) with
  | none => rfl
  | some size =>
    obtain ⟨_,live,endOffset⟩ := size_bound h
    have smaller : s.endByte ≤ s.offset + size := by
      rw [Setup.endByte]
      cases len : s.count with
      | none => exact Nat.add_le_add_left (Nat.zero_le _) _
      | some count =>
        obtain ⟨_,_,_,eq⟩ := size_iff.mp h
        rw [Setup.slot,len] at eq
        exact Nat.le_of_eq (congrArg (s.offset + ·) eq.symm)
    cases live
    exact False.elim (Nat.not_le_of_gt short (Nat.le_trans smaller endOffset))

theorem starts {s : Setup} (valid : s.valid = true) :
    s.initial ≤ s.maximum ∧ s.maximum ≤ 4096 ∧
    s.slot.size viewId (.live s.block.size) = some (s.count.getD (s.initial-s.offset)) := by
  obtain ⟨inside,size,small⟩ := of_decide_eq_true valid
  exact ⟨size,small,slot_size s _ inside⟩

def resizeEntry : Properties.Method := ⟨["ArrayBuffer","prototype"],"resize","resize",1⟩

theorem resize_intrinsic :
    Constructors.Binds (Properties.standard "ArrayBuffer") ["ArrayBuffer","prototype","resize"]
      resizeEntry ∧ Constructors.isConstructor (.method resizeEntry) = false :=
  ⟨Constructors.lookup_iff.mp rfl,rfl⟩

theorem exact_index {n : Nat} (small : n ≤ 4096) :
    toIndex (Values.Number.ofNat n) = .ok n :=
  index_natural (Nat.le_trans small (by decide))

end JsProof.Test262.DataViewResize
