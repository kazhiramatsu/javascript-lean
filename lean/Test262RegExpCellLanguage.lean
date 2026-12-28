import Test262RegExpCodePoint

/-! Reuse RegExpSetSite with both existing execution engines. The
extra code-unit path admits only simple ASCII terms, dot, and anchors.
m enables line-aware assertions, y affects the search position. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCell
open Objects
open Values (Text)
open RegExpCore (AnswerId)
open StringScripts (World State)
open RegExpSteps (ops)

inductive Rule where
  | points (p : RegExpCodePoint.Rule)
  | units (p : Objects.RegExpContext.Rule)

def plain (c : Nat) : Bool :=
  (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || (48 ≤ c && c ≤ 57) ||
    [32,36,46,94].contains c

def compile (s f : Text) : Option Rule := do
  if f.contains 117 || f.contains 105 then
    return .points (← RegExpCodePoint.compile s f)
  else if !s.isEmpty && s.all plain then
    return .units (← RegExpModifier.compile ⟨s,some f⟩).rule
  else none

def accepts : Rule → Text → Bool
  | .points p => RegExpCodePoint.accepts p
  | .units p => RegExpCore.supported p.header

def run : Rule → World → ObjectId → Text → Option (Outcome State AnswerId)
  | .points p => RegExpCodePoint.run p
  | .units p => Objects.RegExpContext.run ops p

def Executed : Rule → World → ObjectId → Text → Outcome State AnswerId → Prop
  | .points p => RegExpCodePoint.Executed p
  | .units p => Objects.RegExpContext.Executed ops p

theorem run_iff : run p h i s = some out ↔ Executed p h i s out := by
  cases p with
  | points => exact RegExpCodePoint.run_iff
  | units => exact Objects.RegExpContext.run_iff

def language : RegExpSetSite.Language Rule where
  compile := compile
  accepts := accepts
  run := run
  Executed := Executed
  checked := run_iff

end JsProof.Test262.RegExpCell
