import ObjectIntlRoundPrecision
import ObjectIntlDigitsRules

/-!
ToRawFixed and ToRawPrecision. Check the chosen decade arithmetically,
so a width estimate could cause rejection but could not pick two points
in the wrong decade. Zero precision formatting is a separate rule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Round
open Digits (Limits Parts)
abbrev fixedAt (mode : Mode) (x : Decimal) (f : Limits) (step : Nat) :=
  toFixed f.high step (f.high - f.low) ((fixed f.high step).pick mode x)

def precisionAt (mode : Mode) (x : Decimal) (s : Limits) : Option Raw :=
  let g := significant s.high x
  if x.coefficient = 0 then some ⟨0,s.high-1,0,s.high-s.low⟩
  else if decide (0 < s.high) &&
    decide (g.den x * 10^(s.high-1) ≤ g.num x) && decide (g.num x < g.den x * 10^s.high)
  then some (toPrecision g s.high (s.high-s.low) (g.pick mode x)) else none

def Fixed (mode : Mode) (x : Decimal) (f : Limits) (step : Nat) (r : Raw) :=
  let g := fixed f.high step
  ∃ q, Quantized (mode.unsigned x.negative) (g.num x) (g.den x) q ∧
    r = toFixed f.high step (f.high - f.low) q

theorem fixedDone (mode : Mode) (x : Decimal) (f : Limits) {step} (ok : 0 < step) :
    Fixed mode x f step (fixedAt mode x f step) :=
  ⟨(fixed f.high step).pick mode x,
   quantized _ _ (Grid.positive (g:=fixed f.high step) ok x),rfl⟩

inductive Precision (mode : Mode) (x : Decimal) (s : Limits) : Raw → Prop where
  | zero (empty : x.coefficient = 0) :
      Precision mode x s ⟨0,s.high-1,0,s.high-s.low⟩
  | scaled {g q}
      (nonzero : x.coefficient ≠ 0)
      (scale : g = significant s.high x)
      (nearest : Adjacent s.high (Grid.num g x) (Grid.den g x))
      (rounded : Quantized (mode.unsigned x.negative) (g.num x) (g.den x) q) :
      Precision mode x s (toPrecision g s.high (s.high-s.low) q)

theorem precisionDone {mode x s r} (ok : precisionAt mode x s = some r) :
    Precision mode x s r := by
  unfold precisionAt at ok
  dsimp only at ok
  split at ok
  next empty => cases ok; exact .zero empty
  next nonzero =>
    split at ok
    next interval =>
      cases ok
      rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at interval
      have step : 0 < (significant s.high x).step := by
        unfold significant
        rw [ite_eq_right nonzero]
        exact Nat.succ_pos _
      have pos := Grid.positive step x
      exact .scaled nonzero rfl (adjacent pos ⟨interval.1.1,interval.1.2,interval.2⟩) (quantized _ _ pos)
    next => contradiction

end JsProof.Objects.Intl.Round
