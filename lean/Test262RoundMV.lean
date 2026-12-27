import Test262RoundMVWindow

/-! Exact and standard-permitted readings must agree. Checking the
exact coefficient too makes this operation safe for a lexer whose
integer token may originate in an exact hexadecimal literal. Binary64
rounding and the sign of zero come from Decimal.ofRatio. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RoundMV
open Values (Number)

structure Literal where
  negative : Bool
  coefficient : Nat
  exponent : Int
  deriving Repr, Lean.ToExpr

def Literal.Admitted (l : Literal) :=
  l.coefficient < 10^40 ∧ l.exponent.natAbs ≤ 4096

instance : Decidable (Literal.Admitted l) := by unfold Literal.Admitted; infer_instance

def rounded (l : Literal) (c : Nat) (x : Number) :=
  let r := Decimal.parts c l.exponent
  Decimal.Rounded l.negative r.1 r.2 x

def convert (l : Literal) (c : Nat) : Option Number :=
  let r := Decimal.parts c l.exponent
  Decimal.ofRatio l.negative r.1 r.2

theorem convert_iff : convert l c = some x ↔ rounded l c x := Decimal.ofRatio_iff ..

def Stable (l : Literal) (x : Number) : Prop :=
  l.Admitted ∧ rounded l l.coefficient x ∧ (∃ m, Choice l.coefficient m) ∧
    ∀ m, Choice l.coefficient m → rounded l m x

def matchesAll (l : Literal) (x : Number) : Bool :=
  let w := candidate l.coefficient
  decide (convert l w.low = some x) &&
    (decide (w.low = l.coefficient) || decide (convert l w.high = some x))

theorem matches_iff {l : Literal} (admitted : l.Admitted) :
    matchesAll l x = true ↔ ∀ m, Choice l.coefficient m → rounded l m x := by
  let w := candidate l.coefficient
  have fits : w.Fits l.coefficient := candidate_fits admitted.1
  change (decide (convert l w.low = some x) &&
    (decide (w.low = l.coefficient) || decide (convert l w.high = some x))) = true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq,convert_iff]
  by_cases zeros : w.low = l.coefficient
  · rw [decide_eq_true zeros,Bool.true_or,eq_self,and_true]
    constructor
    · intro base m chosen
      have same := (Window.trailing fits zeros).mp chosen
      rw [same,← zeros]
      exact base
    · exact fun every => every _ (.lower fits)
  · rw [decide_eq_false zeros,Bool.false_or,decide_eq_true_eq,convert_iff]
    constructor
    · rintro ⟨first,last⟩ m chosen
      rcases (Window.choices fits).mp chosen with rfl | ⟨_,rfl⟩
      · exact first
      · exact last
    · exact fun every => ⟨every _ (.lower fits),every _ (.upper fits zeros)⟩

def evaluate (l : Literal) : Option Number :=
  if l.Admitted then do
    let x ← convert l l.coefficient
    if matchesAll l x then some x else none
  else none

theorem evaluate_iff : evaluate l = some x ↔ Stable l x := by
  rw [evaluate]
  split
  next accepted =>
    constructor
    · intro hit
      cases eq : convert l l.coefficient with
      | none => rw [eq] at hit; cases hit
      | some y =>
        rw [eq] at hit
        change (if matchesAll l y then some y else none) = some x at hit
        split at hit
        next all =>
          cases hit
          exact ⟨accepted,convert_iff.mp eq,⟨_,.lower (candidate_fits accepted.1)⟩,
            (matches_iff accepted).mp all⟩
        next => cases hit
    · rintro ⟨_,exactValue,_,all⟩
      rw [convert_iff.mpr exactValue]
      change (if matchesAll l x then some x else none) = some x
      rw [ite_eq_left ((matches_iff accepted).mpr all)]
  next bad => exact ⟨fun h => (by cases h),fun h => False.elim (bad h.1)⟩

theorem choice_unique {l : Literal} (stable : Stable l x) (choice : Choice l.coefficient m)
    (other : rounded l m y) : y = x :=
  Option.some.inj ((convert_iff.mpr other).symm.trans
    (convert_iff.mpr (stable.2.2.2 m choice)))

theorem narrow (good : Decimal.admitted c e = true) :
    evaluate ⟨b,c,e⟩ = Decimal.ofParts b c e := by
  obtain ⟨small,cap⟩ := (Bool.and_eq_true ..).mp good
  have low : c < 10^20 := of_decide_eq_true small
  have bound : Literal.Admitted ⟨b,c,e⟩ :=
    ⟨Nat.lt_trans low (by decide),of_decide_eq_true cap⟩
  rw [Decimal.ofParts,ite_eq_left good]
  change evaluate ⟨b,c,e⟩ = convert ⟨b,c,e⟩ c
  cases eq : convert ⟨b,c,e⟩ c with
  | none =>
    rw [evaluate,ite_eq_left bound]
    exact congrArg (fun opt : Option Number =>
      opt.bind (fun x => if matchesAll ⟨b,c,e⟩ x then some x else none)) eq
  | some x =>
    have exactValue := convert_iff.mp eq
    refine evaluate_iff.mpr ⟨bound,exactValue,⟨_,(Window.short low).mpr rfl⟩,?_⟩
    intro m chosen
    rw [(Window.short low).mp chosen]
    exact exactValue

theorem divergent {l : Literal} {w : Window}
    (fits : w.Fits l.coefficient) (extra : w.low ≠ l.coefficient)
    (lower : convert l w.low = some x) (upper : convert l w.high = some y) (diff : x ≠ y) :
    evaluate l = none ∧
      (∃ m, Choice l.coefficient m ∧ rounded l m x) ∧
      (∃ m, Choice l.coefficient m ∧ rounded l m y) := by
  refine ⟨?_,⟨_,.lower fits,convert_iff.mp lower⟩,
    ⟨_,.upper fits extra,convert_iff.mp upper⟩⟩
  cases hit : evaluate l with
  | none => rfl
  | some n =>
    have fixed := evaluate_iff.mp hit
    have a := choice_unique fixed (.lower fits) (convert_iff.mp lower)
    have b := choice_unique fixed (.upper fits extra) (convert_iff.mp upper)
    exact False.elim (diff (a.trans b.symm))

end JsProof.Test262.RoundMV
