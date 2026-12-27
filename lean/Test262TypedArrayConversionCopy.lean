import Test262TypedArrayConversionField

/-! A copy between different element types reads the source element
before converting again. Binary64 preserves all Numbers. A signed
32-bit intermediary preserves each low 8, 16 or 32-bit residue.
This argument does not extend to clamping or to floating targets. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayConversion
open Objects DataViews
open TypedArrayFamily (firstFresh)
open ByteConversions (Field Row)
open Values (Number Datum)

def throughInt : Field → Bool
  | .int8 | .uint8 | .int16 | .uint16 | .uint32 => true
  | _ => false

theorem int_shape {f : Field} (eligible : throughInt f = true) :
    f ≠ .clamped ∧ f ≠ .int32 ∧ f.format.floating = false ∧
      (256^f.format.width : Nat) ∣ 256^4 := by
  cases f <;> first | decide | cases eligible

theorem live_shared {h : TypedArrayBrands.Store} (fresh : firstFresh ≤ h.next)
    {f : Field} (allowed : throughInt f = true ∨ f = .int32) :
    Live ⟨h,f,true⟩ := by
  refine ⟨TypedArrayInstances.allocate _ _ fresh,?_,?_⟩
  · change 0 < 4 / (element f).bytes
    cases f <;> first | decide | cases allowed with
      | inl bad => cases bad
      | inr bad => cases bad
  · intro _
    change (4 / (element f).bytes) * (element f).bytes = 4
    cases f <;> first | decide | cases allowed with
      | inl bad => cases bad
      | inr bad => cases bad

theorem through_float64 {f : Field} {x y : Datum} (ok : Row f x y) :
    ∃ mid, Row .float64 x mid ∧ Row f mid y := by
  obtain ⟨n,converted,correct⟩ := ok
  exact ⟨.number n,⟨n,converted,Format.float64.encodeFloat n,n.isNaN,rfl,Format.binary64 n⟩,n,rfl,correct⟩

def signed32 (x : Number) : Number := .ofInt (Format.int32.interpret (integral x))

theorem low_bits {width : Nat} (divides : (256^width : Nat) ∣ 256^4) (z : Int) :
    residue width (Format.int32.interpret z) = residue width z := by
  have divides' : ((256^width : Nat) : Int) ∣ ((256^4 : Nat) : Int) := by
    obtain ⟨k,eq⟩ := divides
    exact ⟨(k : Int),(congrArg Int.ofNat eq).trans (Int.natCast_mul ..)⟩
  change (z.bmod (256^4) % (256^width : Nat)).toNat = (z % (256^width : Nat)).toNat
  rw [← Int.emod_emod_of_dvd (z.bmod (256^4)) divides',Int.bmod_emod,
    Int.emod_emod_of_dvd z divides']

theorem narrow {f : Field} (eligible : throughInt f = true) (n : Number) :
    f.format.encode (ByteConversions.input f (signed32 n)) =
    f.format.encode (ByteConversions.input f n) := by
  obtain ⟨_,_,_,divides⟩ := int_shape eligible
  have exact32 := integral_exact (Format.int32.integer_exact rfl rfl (integral n))
  have small : residue f.format.width (integral (signed32 n)) =
      residue f.format.width (integral n) := by
    rw [signed32,exact32,low_bits divides]
  have store (m : Number) : f.format.encode (ByteConversions.input f m) =
      some (residue f.format.width (integral m),false) := by
    cases f <;> first | rfl | cases eligible
  rw [store,store,small]

theorem through_int32 {f : Field} {x y : Datum} (eligible : throughInt f = true)
    (ok : Row f x y) : ∃ mid, Row .int32 x mid ∧ Row f mid y := by
  obtain ⟨n,converted,word,nan,encoded,decoded⟩ := ok
  refine ⟨.number (signed32 n),⟨n,converted,residue 4 (integral n),false,rfl,?_⟩,
    ⟨signed32 n,rfl,word,nan,(narrow eligible n).trans encoded,decoded⟩⟩
  exact Format.int32.from_residue (integral n)

end JsProof.Test262.TypedArrayConversion
