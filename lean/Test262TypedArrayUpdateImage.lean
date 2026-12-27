import Test262TypedArrayWriteReadback
import Test262TypedArrayWriteDefine

/-! Compact projection for a sequence of indexed operations.
A value at an in-bounds cell denotes an actual decoding at the
corresponding byte span. Undefined size records an unavailable
layout. The family is a set of possible concrete element codecs. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayUpdate
open Objects TypedArrays
open TypedArrayFamily (Family)
open TypedArrayWrite (Layout State)
open TypedArrayIndex (Classified Valid)
open Values (Number Datum)

structure Image where
  family : Family
  size : Option Nat
  cell : Nat → Objects.Value

def Image.big (a : Image) := decide (a.family = .big)

def Image.index (a : Image) (n : Number) : Option Nat := do
  let .ofNat i ← ByteConversions.integer (.number n) | none
  let size ← a.size
  if n ≠ .negZero ∧ i < size then return i else none

def Image.own (a : Image) (n : Number) :=
  (a.index n).map fun i => Descriptor.fresh (a.cell i)

def Image.supports (a : Image) (v : Datum) :=
  (a.family.elements true).all fun k => TypedArrayIndex.exactCell k v

def Image.update (a : Image) (i : Nat) (v : Datum) :=
  {a with cell := fun j => if i = j then .primitive v else a.cell j}

structure Mirrors (a : Image) (c : Layout) (s : State S) : Prop where
  family : a.family.contains c.view.element = true
  agrees : a.big = TypedArrayWrite.isBig c.view.element
  size : (c.record s).length = a.size
  cells : ∀ count, a.size = some count → ∀ j, j < count →
    a.cell j = (c.snapshot s).value j

variable {S : Type} {a : Image} {c : Layout} {s t : State S} {n : Number} {d : Datum} {i : Nat}

theorem Mirrors.valid (ok : Mirrors a c s) :
    a.index n = some i ↔ Valid (c.record s) n i := by
  constructor
  · intro yes
    obtain ⟨z,integer,tail⟩ := Assign.bind_some_iff.mp yes
    cases z with
    | negSucc => cases tail
    | ofNat j =>
      obtain ⟨count,length,last⟩ := Assign.bind_some_iff.mp tail
      split at last
      · rename_i allowed
        cases last
        exact ⟨ByteConversions.integer_iff.mp integer,allowed.1,count,ok.size.trans length,allowed.2⟩
      · cases last
  · rintro ⟨integral,sign,count,length,less⟩
    have total := ok.size.symm.trans length
    rw [Image.index,ByteConversions.integer_iff.mpr integral]
    dsimp only [Bind.bind,Option.bind]
    rw [total];dsimp only
    rw [ite_eq_left ⟨sign,less⟩];rfl

theorem Mirrors.missing (ok : Mirrors a c s) (miss : a.index n = none) :
    ∀ j, ¬Valid (c.record s) n j := by
  intro j hit
  rw [ok.valid.mpr hit] at miss;cases miss

theorem Mirrors.own (ok : Mirrors a c s) (n : Number) :
    a.own n = (c.snapshot s).descriptor n := by
  rw [Image.own]
  cases found : a.index n with
  | none => exact (TypedArrayIndex.absent_iff.mpr (ok.missing found)).symm
  | some j =>
    have valid := ok.valid.mp found
    obtain ⟨count,length,short⟩ := valid.bound
    refine (TypedArrayIndex.descriptor_iff.mpr ⟨j,valid,?_⟩).symm
    exact congrArg Descriptor.fresh (ok.cells _ (ok.size.symm.trans length) _ short)

theorem Mirrors.encoded (ok : Mirrors a c s) (exact : a.supports d = true) :
    ByteConversions.Encoded (TypedArrayResize.format c.view.element)
      (TypedArrayIndex.converted c.view.element d) d := by
  have covered := (a.family.admitted c.view.element true).mpr ⟨ok.family,.inl rfl⟩
  exact ByteConversions.compare_iff.mp ((Values.checked_all _ _).mp exact _ covered)

theorem Mirrors.updated (ok : Mirrors a c s) (valid : Valid (c.record s) n i)
    (exact : a.supports d = true) (wrote : TypedArrayWrite.Mutation c s n d t) :
    Mirrors (a.update i d) c t := by
  refine ⟨ok.family,ok.agrees,?_,?_⟩
  · rw [wrote.record];exact ok.size
  intro count size j short
  change (if i = j then Objects.Value.primitive d else a.cell j) = _
  by_cases same : i = j
  · subst j;rw [ite_eq_left rfl]
    exact ((wrote.readback valid).mpr (ok.encoded exact)).symm
  · rw [ite_eq_right same,wrote.other valid same]
    exact ok.cells count size j short

end JsProof.Test262.TypedArrayUpdate
