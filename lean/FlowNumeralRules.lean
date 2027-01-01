import FlowNumeral
import Test262DecimalEquiv
import NumberPrecision

/-!
A token retains the entire spelling. Small integer tokens denote the
same binary64 as nearest-even rounding of their mathematical value.
A wider decimal must agree under every admitted rounding choice.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option exponentiation.threshold 4096
namespace JsProof.Flow.Reader.Numeric
open Values (Number Text)
open Test262

theorem tail_complete (decimal point sign : Bool) (cs : List Char) :
    (tail decimal point sign cs).1 ++ (tail decimal point sign cs).2 = cs := by
  induction cs generalizing point sign with
  | nil => rfl
  | cons c cs ih =>
    rw [tail]
    split
    · exact congrArg (c :: ·) (ih _ _)
    · rfl

theorem take_complete (c : Char) (cs : List Char) :
    (take c cs).1 ++ (take c cs).2 = c :: cs ∧ (take c cs).1 ≠ [] := by
  exact ⟨congrArg (c :: ·) (tail_complete _ _ _ _), List.cons_ne_nil _ _⟩

theorem small_exact {n : Nat} (ok : n ≤ 2^53) :
    Decimal.ofRatio false n 1 = some (.ofNat n) := by
  have same : n * Decimal.scale = n * Decimal.scale * 1 := (Nat.mul_one _).symm
  rw [Decimal.ofRatio_congr false (by decide) Decimal.scale_pos same]
  exact Decimal.finite_roundtrip (Number.natural_exact ok)

theorem stable_eq (n : Nat) (e : Int) :
    stable n e = RoundMV.evaluate ⟨false,n,e⟩ := by
  rw [stable]
  split
  · exact (RoundMV.narrow ‹_›).symm
  · rfl

theorem stable_small {n : Nat} (ok : n ≤ 2^53) :
    stable n 0 = some (.ofNat n) := by
  have good : Decimal.admitted n 0 = true := (Decimal.admitted_iff ..).mpr
    ⟨Nat.lt_of_le_of_lt ok (by decide),by decide⟩
  rw [stable,ite_eq_left good,Decimal.ofParts,ite_eq_left good]
  change Decimal.ofRatio false (n * 1) 1 = _
  rw [Nat.mul_one]
  exact small_exact ok

def round : NumericText.Literal → Option Number
  | .integer n => Decimal.ofRatio false n 1
  | .decimal false n e => RoundMV.evaluate ⟨false,n,e⟩
  | _ => none

def asValue (x : Number) : Val := .primitive (.number x)

theorem deliver_eq (lit : NumericText.Literal) :
    (deliver lit).map TokenValue.value = (round lit).map asValue := by
  cases lit with
  | infinity => rfl
  | integer n =>
    rw [deliver,round]
    split
    next h => rw [small_exact h]; rfl
    next => cases Decimal.ofRatio false n 1 <;> rfl
  | decimal negative n e =>
    cases negative with
    | true => rfl
    | false =>
      rw [deliver,round,← stable_eq]
      split
      next h => rw [h.1,stable_small h.2]; rfl
      next => cases stable n e <;> rfl

theorem round_agrees {lit : NumericText.Literal} {x y : Number}
    (actual : round lit = some x) (reference : NumericText.Value (some lit) y) : x = y := by
  have eval := (NumericText.evaluate_iff ..).mpr reference
  cases lit with
  | infinity => cases actual
  | integer => exact Option.some.inj (actual.symm.trans eval)
  | decimal b n e =>
    cases b with
    | true => cases actual
    | false =>
      rw [round,RoundMV.narrow ((Decimal.admitted_iff ..).mpr
        ⟨reference.1,reference.2.1⟩)] at actual
      exact Option.some.inj (actual.symm.trans eval)

variable {bigint : Bool} {s ds : Text} {t : TokenValue} {n base : Nat} {x : Number}

theorem read_iff : read bigint s = some t ↔
    ∃ a digits, Numeral.shape s = some a ∧ a.legacy = false ∧
      Numeral.Spelling a.base false a.digits digits ∧ finish bigint a.base digits = some t := by
  constructor
  · intro h
    rw [read] at h
    cases ha : Numeral.shape s with
    | none => rw [ha] at h; cases h
    | some a =>
      rw [ha] at h
      change (do
        guard (!a.legacy)
        let digits ← Numeral.strip a.base false a.digits
        finish bigint a.base digits) = some t at h
      cases old : a.legacy with
      | true => rw [old] at h; cases h
      | false =>
        rw [old] at h
        cases hd : Numeral.strip a.base false a.digits with
        | none => rw [hd] at h; cases h
        | some digits =>
          rw [hd] at h
          exact ⟨a,digits,rfl,old,Numeral.spelling hd,h⟩
  · rintro ⟨a,digits,ha,old,hd,h⟩
    rw [read,ha]
    change (do
      guard (!a.legacy)
      let digits ← Numeral.strip a.base false a.digits
      finish bigint a.base digits) = some t
    rw [old,hd.result]
    exact h

theorem finish_bigint : finish true base ds = some (.bigint n) ↔
    NumericText.integer base ds = some (.integer n) := by
  rw [finish,ite_eq_left rfl]
  cases NumericText.integer base ds with
  | none => exact ⟨fun h => (by cases h),fun h => (by cases h)⟩
  | some lit =>
    cases lit with
    | integer k =>
      constructor
      · intro h; cases h; rfl
      · intro h; cases h; rfl
    | _ => exact ⟨fun h => (by cases h),fun h => (by cases h)⟩

theorem bigint_iff : read true s = some (.bigint n) ↔
    ∃ a digits, Numeral.shape s = some a ∧ a.legacy = false ∧
      Numeral.Spelling a.base false a.digits digits ∧
      NumericText.integer a.base digits = some (.integer n) := by
  rw [read_iff]
  constructor
  · rintro ⟨a,digits,ha,old,hd,h⟩
    exact ⟨a,digits,ha,old,hd,finish_bigint.mp h⟩
  · rintro ⟨a,digits,ha,old,hd,h⟩
    exact ⟨a,digits,ha,old,hd,finish_bigint.mpr h⟩

theorem finish_number (hit : finish false base ds = some t) :
    ∃ lit y, Numeral.magnitude base ds = some lit ∧ round lit = some y ∧ t.value = asValue y := by
  rw [finish,ite_eq_right (by decide)] at hit
  cases hl : Numeral.magnitude base ds with
  | none => rw [hl] at hit; cases hit
  | some lit =>
    rw [hl] at hit
    change deliver lit = some t at hit
    have agree := deliver_eq lit
    rw [hit] at agree
    cases hy : round lit with
    | none => rw [hy] at agree; cases agree
    | some y =>
      rw [hy] at agree
      exact ⟨lit,y,rfl,hy,Option.some.inj agree⟩

theorem agrees (hit : read false s = some t) (ref : Numeral.Denotes true s x) :
    t.value = asValue x := by
  obtain ⟨a,ds,ha,_,hd,fin⟩ := read_iff.mp hit
  obtain ⟨lit,y,hl,hy,hv⟩ := finish_number fin
  obtain ⟨a',ds',lit',ha',_,hd',hl',val⟩ := ref
  cases Option.some.inj (ha'.symm.trans ha)
  cases hd'.unique hd
  cases Option.some.inj (hl'.symm.trans hl)
  exact hv.trans (congrArg asValue (round_agrees hy val))

/-- Once the scanner has identified a decimal, the parser emits a token
for exactly the values shared by all admissible readings. -/
theorem decimal_iff {e : Int} {a : Numeral.Shape}
    (form : Numeral.shape s = some a) (modern : a.legacy = false)
    (spelling : Numeral.Spelling a.base false a.digits ds)
    (magnitude : Numeral.magnitude a.base ds = some (.decimal false n e)) :
    (∃ token, read false s = some token ∧ token.value = asValue x) ↔
      RoundMV.Stable ⟨false,n,e⟩ x := by
  have same : read false s = deliver (.decimal false n e) := by
    rw [read,form]
    change (do
      guard (!a.legacy)
      let digits ← Numeral.strip a.base false a.digits
      finish false a.base digits) = _
    rw [modern,spelling.result]
    change finish false a.base ds = _
    rw [finish,ite_eq_right (by decide),magnitude]
    rfl
  have eq := deliver_eq (.decimal false n e)
  rw [← same,round] at eq
  constructor
  · rintro ⟨token,hit,val⟩
    rw [hit,Option.map_some,val] at eq
    apply RoundMV.evaluate_iff.mp
    cases hy : RoundMV.evaluate ⟨false,n,e⟩ with
    | none => rw [hy] at eq; cases eq
    | some y =>
      rw [hy] at eq
      cases eq
      rfl
  · intro all
    rw [RoundMV.evaluate_iff.mpr all] at eq
    cases ht : read false s with
    | none => rw [ht] at eq; cases eq
    | some t =>
      rw [ht] at eq
      exact ⟨t,rfl,Option.some.inj eq⟩

theorem decimal_choice {e : Int} {m : Nat} {a : Numeral.Shape}
    (form : Numeral.shape s = some a) (modern : a.legacy = false)
    (spelling : Numeral.Spelling a.base false a.digits ds)
    (magnitude : Numeral.magnitude a.base ds = some (.decimal false n e))
    (hit : read false s = some t) (choice : RoundMV.Choice n m)
    (rounded : RoundMV.rounded ⟨false,n,e⟩ m x) : t.value = asValue x := by
  obtain ⟨a',ds',form',_,spelling',fin⟩ := read_iff.mp hit
  cases Option.some.inj (form'.symm.trans form)
  cases spelling'.unique spelling
  obtain ⟨lit,y,hl,hy,hv⟩ := finish_number fin
  cases Option.some.inj (magnitude.symm.trans hl)
  have all := (decimal_iff form modern spelling magnitude).mp ⟨_,hit,hv⟩
  rw [RoundMV.choice_unique all choice rounded]
  exact hv

end JsProof.Flow.Reader.Numeric
