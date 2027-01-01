import JSourceIndexRead
import JSourceReplayKey

/-! The port's exact decimal path and the binary64 fixed-point grid
used by the existing Test262 number reader. No finite enumeration is
needed to prove this for all integers through 2^53. -/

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

open JsProof.Test262
set_option exponentiation.threshold 4096

theorem NumberInput.on_grid {t d m : Nat} (positive : 0 < d)
    (finite : m ≤ Binary64.infinity) (exactValue : Decimal.point d m = t) :
    Decimal.Nearest t d m := by
  refine ⟨finite,fun n _ => ?_⟩
  rcases Nat.lt_trichotomy m n with lt | eq | gt
  · have h := Decimal.point_lt positive lt
    right
    left
    rw [Decimal.error,Decimal.error,Binary64.distance,Binary64.distance]
    omega
  · exact .inl eq
  · have h := Decimal.point_lt positive gt
    right
    left
    rw [Decimal.error,Decimal.error,Binary64.distance,Binary64.distance]
    omega

theorem NumberInput.ratio {x : Nat} (small : x ≤ 2^53) :
    Decimal.ofRatio false x 1 = some (.ofNat x) := by
  obtain ⟨bound,eq⟩ := Binary64.integer_exact small
  apply (Decimal.ofRatio_iff _ _ _ _).mpr
  refine ⟨Nat.zero_lt_one,Binary64.integerMagnitude x,
    NumberInput.on_grid Nat.zero_lt_one (Nat.le_of_lt bound) ?_,rfl⟩
  rw [Decimal.point,Nat.mul_one,eq]
  rfl

theorem NumberInput.decimal {x : Nat} (small : x ≤ 2^53) :
    decimalParts x.repr = some (.ofNat x) := by
  have noNeg := NumberInput.no_start (pat := "-") (c := '-') (by decide) (by decide) x
  have noPos := NumberInput.no_start (pat := "+") (c := '+') (by decide) (by decide) x
  have sepE : x.repr.splitOn "e" = [x.repr] :=
    NumberInput.unsplit (NumberInput.no_digit (by decide +kernel) _)
  have sepF : x.repr.splitOn "." = [x.repr] :=
    NumberInput.unsplit (NumberInput.no_digit (by decide +kernel) _)
  have noInf : (x.repr == "Infinity") = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have no := NumberInput.no_digit (c := 'I') (by decide) x
    rw [eq_of_beq h] at no
    exact no (by decide)
  have exp : "0".startsWith "+" = false := by decide +kernel
  have head : [x.repr].headD "" = x.repr := rfl
  have rest (s : String) : [x.repr][1]?.getD s = s := rfl
  unfold decimalParts
  simp only [noNeg,noPos,Bool.false_or,Bool.false_eq_true,↓reduceIte,noInf,NumberInput.folded,
    sepE,sepF,exp,head,rest,String.append_empty,exponentZero,NumberInput.magnitude]
  change (if (x == 0 || decide ((0:Int) < -Int.ofNat (toString x).length - 325))
    then some Number.posZero else Decimal.ofRatio false (x * 1) 1) = _
  rw [Nat.mul_one,NumberInput.ratio small]
  split
  next h =>
    rw [Bool.or_eq_true,beq_iff_eq,decide_eq_true_iff,Int.ofNat_eq_natCast] at h
    rw [show x = 0 by omega]
    rfl
  · rfl

theorem NumberInput.rendered (x : Nat) :
    String.ofList ((ByteIndex.digits x).map Char.ofNat) = x.repr := by
  rw [ByteIndex.digits,List.map_map,Nat.repr_eq_ofList_toDigits]
  simp only [Function.comp_def,Char.ofNat_toNat,List.map_id_fun',id_eq]

theorem NumberInput.nonempty (x : Nat) : ByteIndex.digits x ≠ [] :=
  fun h => Nat.toDigits_ne_nil (List.map_eq_nil_iff.mp h)

theorem NumberInput.valid (x : Nat) : Text.Valid (ByteIndex.digits x) := by
  intro u inside
  have bounds := NumberInput.digit inside
  omega

private theorem dropSpaces (s : Text) (onlyDigits : ∀ u ∈ s, 48 ≤ u ∧ u ≤ 57) :
    s.dropWhile ByteIndex.spaces = s := by
  cases s with
  | nil => rfl
  | cons c cs =>
    have ⟨lo,hi⟩ := onlyDigits c (.head _)
    have ok : ByteIndex.spaces c = false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      simp only [ByteIndex.spaces,Bool.or_eq_true,Bool.and_eq_true,
        List.contains_iff_mem,List.mem_cons,List.not_mem_nil,decide_eq_true_eq,or_false] at bad
      omega
    rw [List.dropWhile_cons,ok]
    rfl

theorem NumberInput.read {x : Nat} (small : x ≤ 2^53) :
    fromText (ByteIndex.digits x) = .ofNat x := by
  have allDigits (u : Nat) (h : u ∈ ByteIndex.digits x) := NumberInput.digit h
  rw [StringReplay.decimal (k := ByteIndex.digits x) x.repr (NumberInput.digits _)
    _ (List.isEmpty_eq_false_iff.mpr (NumberInput.nonempty _))
    _ (NumberInput.rendered _) _,NumberInput.decimal small]
  · rfl
  · rw [dropSpaces _ allDigits,
      dropSpaces _ (fun u h => allDigits u (List.mem_reverse.mp h)),List.reverse_reverse]
  · apply List.any_eq_false.mpr
    intro u hit bad
    have d := allDigits u hit
    rw [decide_eq_true_iff] at bad
    omega
  · rw [NumberInput.folded]
    exact NumberInput.no_start (c := 'x') (by decide) (by decide) _

theorem NumberInput.signed {x : Nat} (small : x ≤ 2^53) :
    StringReplay.signed (ByteIndex.digits x) = signed32 (x : Int) := by
  rw [StringReplay.signed,NumberInput.read small,truncated,Number.natural_exact small]
  change signed32 (Int.ofNat (x * 2^1074 / 2^1074)) = _
  rw [Nat.mul_div_cancel x (Nat.pow_pos (by decide)),Int.ofNat_eq_natCast]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.NumberInput.on_grid
#print axioms JsProof.JSCert.Source.NumberInput.ratio
#print axioms JsProof.JSCert.Source.NumberInput.decimal
#print axioms JsProof.JSCert.Source.NumberInput.rendered
#print axioms JsProof.JSCert.Source.NumberInput.nonempty
#print axioms JsProof.JSCert.Source.NumberInput.valid
#print axioms JsProof.JSCert.Source.NumberInput.read
#print axioms JsProof.JSCert.Source.NumberInput.signed
