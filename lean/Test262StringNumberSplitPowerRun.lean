import Test262StringNumberSplitPowerStep

/-! Check a single rounded receiver, followed by both the earlier
and later invocations on that same input. Every allowed decimal
coefficient reaches this receiver. Exponentiation remains conditional
on the recorded operand pair. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringNumberSplitPower
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey arrayFn)

open Objects.Compound.Power (Engine Inputs ExactAt)

open StringSplitPower (Power)

open StringSplitPower (Accurate)
open Strings.Protocol (Edition)

def run (p : Program) : Option Unit := do
  let n ← RoundMV.evaluate p.literal
  let (i,h) ← prepare n
  let lim ← p.limit.compute
  let _ ← execute p .es2025 i h lim
  let _ ← execute p .tc39_3009 i h lim
  return ()

def Ran (p : Program) (e : Engine) (n : Number) :=
  ∃ i h lim, Prepared n i h ∧ p.limit.ValueAt e lim ∧
    ∀ ed : Edition, ∃ final, Executed p ed i h lim final

def Verified (p : Program) :=
  ∃ n, RoundMV.Stable p.literal n ∧
    ∀ e, Accurate e (operands p) → Ran p e n ∧
      ∀ c x, RoundMV.Choice p.literal.coefficient c → RoundMV.rounded p.literal c x →
        Ran p e x

def check (p : Program) := (run p).isSome

theorem verified (ok : check p = true) : Verified p := by
  cases hit : run p with
  | none => rw [check,hit] at ok; cases ok
  | some =>
    obtain ⟨n,lit,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨i,h⟩,build,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨lim,power,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨v,second,_⟩ := Assign.bind_some_iff.mp rest
    have stable := RoundMV.evaluate_iff.mp lit
    refine ⟨n,stable,?_⟩
    intro e yes
    have ran : Ran p e n := by
      refine ⟨i,h,lim,prepared build,Power.evaluated power (yes (2,p.limit.exponent) (.head _)),?_⟩
      intro ed
      cases ed with
      | es2025 => exact ⟨u,executed first⟩
      | tc39_3009 => exact ⟨v,executed second⟩
    refine ⟨ran,?_⟩
    intro c x permitted rounded
    rw [RoundMV.choice_unique stable permitted rounded]
    exact ran

end JsProof.Test262.StringNumberSplitPower
