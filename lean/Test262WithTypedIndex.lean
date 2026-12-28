import ObjectTypedArrayElement
import Test262NumberText
import Test262ByteConversionBig

/-!
ES2025 §§7.1.21 and 10.4.5.16. Only recognized canonical numeric keys reach this model. The integer value is exact for every binary64 Number. Witness.length rejects a detached buffer or an out-of-bounds view.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithTyped
open Values (Number Text)
open Objects.TypedArrays (Witness)

def canonical (s : Text) : Option Number := do
  if s = [45,48] then return Number.negZero
  let n ← NumericText.toNumber s
  let text ← NumberText.render n
  guard (text = s)
  pure n

theorem canonical_iff {s n} :
    canonical s = some n ↔
    (s = [45,48] ∧ n = Number.negZero) ∨
    (s ≠ [45,48] ∧ NumericText.toNumber s = some n ∧ NumberText.render n = some s) := by
  unfold canonical
  split
  · rename_i same
    constructor
    · intro h;cases h;exact .inl ⟨same,rfl⟩
    · rintro (⟨_,rfl⟩|⟨h,_⟩)
      · rfl
      · exact False.elim (h same)
  · rename_i diff
    constructor
    · intro h
      obtain ⟨_,parse,h⟩ := Objects.Assign.bind_some_iff.mp h
      obtain ⟨_,render,h⟩ := Objects.Assign.bind_some_iff.mp h
      rw [guard] at h
      split at h
      · rename_i same
        cases h
        rw [same] at render
        exact .inr ⟨diff,parse,render⟩
      · cases h
    · rintro (⟨same,_⟩|⟨_,parse,render⟩)
      · exact False.elim (diff same)
      · rw [parse]
        simp only [Bind.bind,Option.bind,render]
        rw [guard,ite_eq_left True.intro];rfl

def valid (w : Witness) (n : Number) : Bool :=
  match ByteConversions.integer (.number n), w.length with
  | some z,some count => decide (n ≠ .negZero ∧ 0 ≤ z ∧ z.toNat < count)
  | _,_ => false

def InBounds (w : Witness) (n : Number) : Prop :=
  ∃ z count, NumberOps.Exact (.number n) z ∧ w.length = some count ∧
    n ≠ .negZero ∧ 0 ≤ z ∧ z.toNat < count

theorem valid_iff {w n} : valid w n = true ↔ InBounds w n := by
  constructor
  · intro h
    unfold valid at h
    split at h
    · rename_i z count exactValue extent
      exact ⟨z,count,ByteConversions.integer_iff.mp exactValue,extent,of_decide_eq_true h⟩
    · cases h
  · rintro ⟨_,_,num,len,ok⟩
    rw [valid,ByteConversions.integer_iff.mpr num,len]
    exact decide_eq_true ok

theorem nan_invalid (w) : valid w .nan = false := rfl

theorem negative_zero_invalid (w) : valid w .negZero = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,_,_,nz,_⟩ := valid_iff.mp ok
  exact nz rfl

theorem nan_key : canonical [78,97,78] = some .nan := rfl

theorem negative_zero_key : canonical [45,48] = some .negZero := rfl

end JsProof.Test262.WithTyped
