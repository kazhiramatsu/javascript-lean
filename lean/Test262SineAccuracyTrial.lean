import Test262SineClosure

/-!
A diagnostic for an implementation-approximated threshold. The Script compares against the result of 1/65536.0 with >=. Equality therefore throws despite the diagnostic message using <=. The PI constant is a fixed binary64 input, not a claim about the mathematical transcendental constant.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SineAccuracy
open SineClosure (Approx Sample Computes delta calculate difference)
open Compound.BinaryArithmetic (product quotient)
open GeneratorMeta (unpack repack)
open Values (Number Text)

def pi := Number.fromMagnitude false 0x400921fb54442d18
def period := Number.fromMagnitude false 0x401921fb54442d18
def limit := Number.fromMagnitude false 0x3ef0000000000000

theorem constants :
    product (.ofNat 2) pi = some period ∧
    quotient (.ofNat 1) (.ofNat 65536) = some limit ∧ limit ≠ .nan :=
  ⟨by kernel_rfl,by kernel_rfl,by decide⟩

def absolute : Number → Number
  | .nan => .nan
  | .signed _ m => .signed false m

theorem special : absolute .negZero = .posZero ∧ absolute .negInfinity = .posInfinity ∧
    absolute .nan = .nan := ⟨rfl,rfl,rfl⟩

structure Trial where
  zero : Sample
  turn : Sample
  gap : Number

def trial (impl : Approx) (strict : Bool) : Option Trial := do
  let first ← calculate impl strict 4 .posZero
  let x ← product (.ofNat 2) pi
  let second ← calculate impl strict 4 x
  let gap ← difference first.result second.result
  pure ⟨first,second,gap⟩

structure Trace (impl : Approx) (t : Trial) : Prop where
  first : Computes impl .posZero t.zero
  second : Computes impl period t.turn
  gap : difference t.zero.result t.turn.result = some t.gap

theorem trial_iff {impl strict t} : trial impl strict = some t ↔ Trace impl t := by
  constructor
  · intro ok
    obtain ⟨a,one,ok⟩ := unpack ok
    obtain ⟨x,angle,ok⟩ := unpack ok
    rw [constants.1] at angle
    cases angle
    obtain ⟨b,two,ok⟩ := unpack ok
    obtain ⟨g,sub,ok⟩ := unpack ok
    cases ok
    exact ⟨(SineClosure.calculate_iff strict false).mp one,
      (SineClosure.calculate_iff strict false).mp two,sub⟩
  · intro ok
    exact repack ((SineClosure.calculate_iff strict false).mpr ok.first)
      (repack constants.1 (repack ((SineClosure.calculate_iff strict false).mpr ok.second)
        (repack ok.gap rfl)))

theorem total (impl : Approx) : ∃ t, Trace impl t ∧ ∀ strict, trial impl strict = some t := by
  obtain ⟨a,one,_⟩ := SineClosure.total impl .posZero
  obtain ⟨b,two,_⟩ := SineClosure.total impl period
  obtain ⟨g,sub⟩ := SineClosure.difference_total a.result b.result
  have ok : Trace impl ⟨a,b,g⟩ := ⟨one,two,sub⟩
  exact ⟨_,ok,fun _ => trial_iff.mpr ok⟩

theorem Trace.unique {i x y} (left : Trace i x) (right : Trace i y) : x = y :=
  Option.some.inj (((trial_iff (strict := false)).mpr left).symm.trans (trial_iff.mpr right))

def fires (t : Trial) := (absolute t.gap).ge limit

theorem fires_iff (t : Trial) :
    fires t = true ↔ t.gap ≠ .nan ∧ limit.rank ≤ (absolute t.gap).rank := by
  rw [fires,Number.ge_iff]
  have exact : absolute t.gap ≠ .nan ↔ t.gap ≠ .nan := by
    cases t.gap <;> simp [absolute]
  exact ⟨fun h => ⟨exact.mp h.1,h.2.2⟩,
    fun h => ⟨exact.mpr h.1,constants.2.2,h.2⟩⟩

theorem safe_iff (t : Trial) :
    fires t = false ↔ t.gap = .nan ∨ (absolute t.gap).rank < limit.rank := by
  rw [← Bool.not_eq_true,fires_iff]
  constructor
  · intro h
    by_cases bad : t.gap = .nan
    · exact .inl bad
    · exact .inr (Int.lt_of_not_ge (fun ge => h ⟨bad,ge⟩))
  · rintro (h | h) ⟨valid,ge⟩
    · exact valid h
    · exact Int.not_lt_of_ge ge h

end JsProof.Test262.SineAccuracy
