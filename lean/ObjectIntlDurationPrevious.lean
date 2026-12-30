import ObjectTypedArrayElement
import NumberOrder

/-!
The positive, finite branch of a JS nextDown routine.
Fixed one-element Float64 and BigUint64 views share exactly one fresh private
8-byte block. Both byte orders are allowed. The integer update is a BigInt
addition, followed by conversion to the unsigned element format.
ECMA-262 (2025) §§10.4.5.16–18, 23.2.5 and 25.1.3.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration
open Values TypedArrays DataViews

namespace Previous

def f : Fixed := ⟨1,0,.float64,1⟩
def u : Fixed := ⟨2,0,.bigUint64,1⟩

def supports (x : Number) : Bool :=
  x.isFinite && (!x.isZero && (!x.lt (Number.ofNat 0) &&
    (!x.isNaN && decide (0 < x.bits.toNat))))

def down (x : Number) : Number := Number.ofBits (x.bits.toNat - 1).toUInt64

structure Run (x : Number) (little : Bool) (h mid k : Bytes) : Prop where
  branches : x.isFinite = true ∧ x.isZero = false ∧ x.lt (Number.ofNat 0) = false
  lengths : f.record.length = some 1 ∧ u.record.length = some 1
  same : f.span little 0 = u.span little 0
  encode : Format.float64.encode (.primitive (.number x)) = some (x.bits.toNat,false)
  init : Stores (f.span little 0) x.bits.toNat h mid
  operand : u.get .bigUint64 little 0 mid = .primitive (.big (Int.ofNat x.bits.toNat))
  add : Format.bigUint64.encode (.primitive (.big (Int.ofNat x.bits.toNat + (-1)))) =
    some (x.bits.toNat - 1,false)
  update : Stores (u.span little 0) (x.bits.toNat - 1) mid k
  result : f.get .float64 little 0 k = .primitive (.number (down x))

private theorem mod64 {n : Nat} (small : n < 256^8) :
    Int.ofNat n % (256^8 : Nat) = Int.ofNat n :=
  Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr small)

private theorem encoded {w : Nat} (small : w < 256^8) (positive : 0 < w) :
    Format.bigUint64.encode (.primitive (.big (Int.ofNat w + (-1)))) =
      some (w - 1,false) := by
  have sub : Int.ofNat w + (-1) = Int.ofNat (w - 1) :=
    (Int.ofNat_sub positive).symm
  have residueEq : residue 8 (Int.ofNat (w - 1)) = w - 1 := by
    apply Int.ofNat_inj.mp
    rw [residue_nat,mod64 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) small)]
    rfl
  rw [sub]
  change some (residue 8 (Int.ofNat (w - 1)),false) = _
  rw [residueEq]

theorem performed {x : Number} (ok : supports x = true) (little : Bool)
    (h : Bytes) : ∃ mid k, Run x little h mid k := by
  rw [supports,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true',Bool.not_eq_true',
    decide_eq_true_eq] at ok
  obtain ⟨finite,nonzero,direction,normal,positive⟩ := ok
  have enc : Format.float64.encode (.primitive (.number x)) = some (x.bits.toNat,false) := by
    change some (x.bits.toNat,x.isNaN) = _
    rw [normal]
  have small : x.bits.toNat < 256^8 := (Format.encoded enc).1
  let a := f.span little 0
  let mid := a.write x.bits.toNat h
  refine ⟨mid,a.write (x.bits.toNat - 1) mid,
    ⟨finite,nonzero,direction⟩,⟨f.length,u.length⟩,rfl,enc,a.stores _ h,?_,
    encoded small positive,a.stores _ mid,?_⟩
  · change Format.bigUint64.decode (a.read (a.write x.bits.toNat h)) = _
    rw [a.roundtrip h _ small]
    change Value.primitive (.big (Int.ofNat x.bits.toNat % (256^8 : Nat))) = _
    rw [mod64 small]
  · change Format.float64.decode (a.read (a.write (x.bits.toNat - 1) mid)) = _
    rw [a.roundtrip mid _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) small)]
    rfl


end Previous

end JsProof.Objects.Intl.Duration
