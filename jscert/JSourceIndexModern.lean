import JSourceIndexDecimal

/-! Independently parse the same string with Test262's UTF-16 scanner.
Each proof uses the reader, its maximal digit-run judgment and its
rounding relation. Covers every canonical decimal from 0 through 2^53. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Values Test262
set_option exponentiation.threshold 4096

open NumericText

private theorem digitsScan (cs : List Char) (digits : ∀ c ∈ cs, c.isDigit = true)
    (init taken : Nat) :
    Scans 10 init taken (cs.map Char.toNat) ⟨Nat.ofDigitChars 10 cs init,taken + cs.length,[]⟩ := by
  induction cs generalizing init taken with
  | nil => rw [Nat.ofDigitChars_nil]; exact .nil _ _
  | cons c cs ih =>
    have d := digits c (.head _)
    rw [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at d
    have range : 48 ≤ c.toNat ∧ c.toNat ≤ 57 :=
      ⟨UInt32.le_iff_toNat_le.mp d.1,UInt32.le_iff_toNat_le.mp d.2⟩
    have digitOk : NumericText.digit 10 c.toNat = some (c.toNat - 48) := by
      rw [NumericText.digit,ite_eq_left range]
      exact ite_eq_left (by omega)
    rw [List.map_cons,Nat.ofDigitChars_cons,List.length_cons,← Nat.add_assoc,Nat.add_right_comm taken,
      Nat.mul_comm 10]
    exact Scans.next digitOk (ih (fun d h => digits d (.tail _ h)) _ _)

theorem NumberInput.scan (x : Nat) :
    Scans 10 0 0 (ByteIndex.digits x) ⟨x,(ByteIndex.digits x).length,[]⟩ := by
  have h := digitsScan (Nat.toDigits 10 x)
    (fun _ p => Nat.isDigit_of_mem_toDigits (by decide) (by decide) p) 0 0
  rw [Nat.zero_add,Nat.ofDigitChars_ten_toDigits] at h
  rw [ByteIndex.digits,List.length_map]
  exact h

private theorem keep (s : Text) (digits : ∀ u ∈ s, 48 ≤ u ∧ u ≤ 57) :
    s.dropWhile space = s := by
  cases s with
  | nil => rfl
  | cons c cs =>
    have d := digits c (.head _)
    have ok : space c = false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      simp only [space,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at bad
      omega
    rw [List.dropWhile_cons,ok]
    rfl

theorem NumberInput.trimmed (x : Nat) :
    trim (ByteIndex.digits x) = ByteIndex.digits x := by
  have allDigits (u : Nat) (h : u ∈ ByteIndex.digits x) := NumberInput.digit h
  rw [trim,keep _ allDigits,keep _ (fun u h => allDigits u (List.mem_reverse.mp h)),
    List.reverse_reverse]

private theorem second (x u : Nat) (gt : 57 < u) (xs : Text)
    (h : ByteIndex.digits x = 48 :: u :: xs) : False :=
  Nat.not_le_of_gt gt (NumberInput.digit (n := x) (u := u) (show u ∈ ByteIndex.digits x from h ▸ .tail _ (.head _))).2

private theorem unsigned (x : Nat) : sign (ByteIndex.digits x) = (false, ByteIndex.digits x) := by
  rw [sign.eq_3]
  · intro xs h
    exact (by decide : ¬ 48 ≤ 43) (NumberInput.digit (n := x) (u := 43) (show 43 ∈ ByteIndex.digits x from h ▸ .head _)).1
  · intro xs h
    exact (by decide : ¬ 48 ≤ 45) (NumberInput.digit (n := x) (u := 45) (show 45 ∈ ByteIndex.digits x from h ▸ .head _)).1

private theorem notInfinite (x : Nat) :
    (ByteIndex.digits x == [73,110,102,105,110,105,116,121]) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have member : 73 ∈ ByteIndex.digits x := by rw [Invalid.numeric_beq h];exact .head _
  exact (by decide : ¬ 73 ≤ 57) (NumberInput.digit member).2

theorem NumberInput.parsed {x : Nat} (small : x < 10^20) :
    parse (trim (ByteIndex.digits x)) = some (.decimal false x 0) := by
  have skip (n : Nat) : reduce x n = (x,0) := by
    cases n with
    | zero => rfl
    | succ n => rw [reduce,ite_eq_right (fun h => Nat.not_le_of_gt small h.1)]
  have yes : (ByteIndex.digits x).length + 0 > 0 :=
    List.length_pos_iff.mpr (NumberInput.nonempty _)
  rw [NumberInput.trimmed,parse.eq_8 _ (NumberInput.nonempty _)
    (second _ _ (by decide)) (second _ _ (by decide)) (second _ _ (by decide))
    (second _ _ (by decide)) (second _ _ (by decide)) (second _ _ (by decide))]
  rw [decimal.eq_1,unsigned]
  dsimp only
  rw [notInfinite,ite_eq_right (by decide),(NumberInput.scan x).result]
  dsimp only
  rw [skip]
  simp only [guard,yes,↓reduceIte]
  rfl

theorem NumberInput.modern {x : Nat} (small : x ≤ 2^53) :
    toNumber (ByteIndex.digits x) = some (.ofNat x) := by
  have short : x < 10^20 := by omega
  have budget : (ByteIndex.digits x).length ≤ 1024 := by
    rw [ByteIndex.digits,List.length_map]
    exact Nat.le_trans ((Nat.length_toDigits_le_iff (by decide) (by decide)).mpr short)
      (by decide)
  have cost : Decimal.admitted x 0 = true :=
    (Decimal.admitted_iff _ _).mpr ⟨short,by decide⟩
  rw [toNumber,ite_eq_left budget,NumberInput.parsed short,evaluate,
    Decimal.ofParts,ite_eq_left cost]
  change Decimal.ofRatio false (x * 1) 1 = _
  rw [Nat.mul_one,NumberInput.ratio small]

theorem NumberInput.agrees {x : Nat} (small : x ≤ 2^53) :
    Converts (ByteIndex.digits x) (fromText (ByteIndex.digits x)) := by
  rw [← toNumber_iff,NumberInput.read small]
  exact NumberInput.modern small

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.NumberInput.scan
#print axioms JsProof.JSCert.Source.NumberInput.trimmed
#print axioms JsProof.JSCert.Source.NumberInput.parsed
#print axioms JsProof.JSCert.Source.NumberInput.modern
#print axioms JsProof.JSCert.Source.NumberInput.agrees
