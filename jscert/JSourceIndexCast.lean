import JSourceIndexLoop
import JSourceReplayMiss

/-! Classify the string key, both numeric conversion judgments and
the abs/ToString equality test for the full decimal index range. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)

set_option exponentiation.threshold 4096

private theorem encodedUnits (cs : List Char) (bound : ∀ c ∈ cs, c.toNat < 65536) :
    (cs.flatMap fun c =>
      let n := c.toNat
      if n < 65536 then [n] else [55296+(n-65536)/1024,56320+(n-65536)%1024]) =
      cs.map Char.toNat := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons,List.map_cons,bound c (.head _),↓reduceIte,
      List.singleton_append,ih (fun d h => bound d (.tail _ h))]

theorem NumberInput.written {x : Nat} (small : x < 10^10) :
    text (numberString (.ofNat x)) = units (ByteIndex.digits x) := by
  rw [NumberInput.print small,text,Nat.toList_repr,encodedUnits]
  · rfl
  · intro c inside
    exact NumberInput.valid x _ (List.mem_map.mpr ⟨c,inside,rfl⟩)

theorem NumberInput.injective {x y : Nat} :
    units (ByteIndex.digits x) = units (ByteIndex.digits y) ↔ x = y := by
  refine ⟨fun h => ?_,fun e => e ▸ rfl⟩
  have eq : ByteIndex.digits x = ByteIndex.digits y := Datum.text.inj (Value.primitive.inj (T.val.inj h))
  have repr := congrArg (fun ds => String.ofList (ds.map Char.ofNat)) eq
  rw [NumberInput.rendered,NumberInput.rendered] at repr
  exact Option.some.inj ((NumberInput.magnitude x).symm.trans
    ((congrArg String.toNat? repr).trans (NumberInput.magnitude y)))

theorem NumberInput.arithmetic (x : Nat) :
    ByteIndex.Arithmetic x ↔ x < 2147483648 := by
  refine ⟨ByteIndex.small,fun h => ⟨?_,NumberInput.written (by omega)⟩⟩
  exact (NumberInput.signed (by omega : x ≤ 2^53)).trans (underSignBit h)

theorem NumberInput.canonical (x : Nat) :
    StringReplay.canonical x = true ↔ x < 2147483648 :=
  (StringReplay.canonical_iff x).trans (NumberInput.arithmetic x)

theorem NumberInput.absolute (z : Int) : (signed32 z).natAbs ≤ 2147483648 := by
  have lo := Int.emod_nonneg (z + 2147483648) (by decide : (4294967296 : Int) ≠ 0)
  have hi := Int.emod_lt_of_pos (z + 2147483648) (by decide : (0 : Int) < 4294967296)
  unfold signed32
  omega

theorem NumberInput.reprint (s : Text) :
    StringReplay.printed s =
      units (ByteIndex.digits (StringReplay.signed s).natAbs) := by
  unfold StringReplay.printed
  exact NumberInput.written (Nat.lt_of_le_of_lt (NumberInput.absolute _) (by decide))

/-- Even if the input has too many digits to parse exactly, the absolute
value of any signed 32-bit conversion is at most 2^31. -/
theorem NumberInput.roundtrip (x : Nat) :
    StringReplay.different (ByteIndex.digits x) = true ↔ 2147483648 < x := by
  rw [StringReplay.different,StringReplay.adjusted_eq,Bool.not_eq_true',Bool.eq_false_iff]
  change ¬ (units (ByteIndex.digits x) == StringReplay.printed (ByteIndex.digits x)) = true ↔ _
  rw [T.beq_iff,NumberInput.reprint,NumberInput.injective]
  by_cases large : 2147483648 < x
  · exact iff_of_true (Nat.ne_of_gt (Nat.lt_of_le_of_lt (NumberInput.absolute _) large)) large
  rw [NumberInput.signed (show x ≤ 2^53 by omega),eq_comm,signBitRoundTrip,Nat.not_le]

theorem NumberInput.upper {x : Nat} (high : 2147483648 ≤ x) (small : x < 4294967296) :
    StringReplay.signed (ByteIndex.digits x) = (x : Int) - 4294967296 := by
  rw [NumberInput.signed (by omega : x ≤ 2^53),signed32]
  have e : (x : Int) + 2147483648 = ((x : Int) - 2147483648) + 4294967296 := by omega
  rw [e,Int.add_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem NumberInput.hazard (x : Nat) :
    (StringReplay.different (ByteIndex.digits x) = false ∧
      StringReplay.signed (ByteIndex.digits x) < 0) ↔ x = 2147483648 := by
  rw [Bool.eq_false_iff,Ne,NumberInput.roundtrip,Nat.not_lt]
  constructor
  · rintro ⟨lo,neg⟩
    rw [NumberInput.signed (show x ≤ 2^53 by omega)] at neg
    exact (onlyWrappedKey ((signBitRoundTrip _).mpr lo) neg).1
  · rintro rfl
    rw [NumberInput.signed (show 2147483648 ≤ 2^53 by decide)]
    exact ⟨Nat.le_refl _,by decide⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.NumberInput.written
#print axioms JsProof.JSCert.Source.NumberInput.injective
#print axioms JsProof.JSCert.Source.NumberInput.arithmetic
#print axioms JsProof.JSCert.Source.NumberInput.canonical
#print axioms JsProof.JSCert.Source.NumberInput.absolute
#print axioms JsProof.JSCert.Source.NumberInput.reprint
#print axioms JsProof.JSCert.Source.NumberInput.roundtrip
#print axioms JsProof.JSCert.Source.NumberInput.upper
#print axioms JsProof.JSCert.Source.NumberInput.hazard
