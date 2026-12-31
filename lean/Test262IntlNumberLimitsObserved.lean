import Test262IntlNumberLimits

/-!
First failed assertion for the effective string classifications in
Actions 52872118583. This does not attribute any internal conversion
algorithm to the engine, or assert that varying by spelling is required
or permitted. The five probes after the first failure are separate
counterfactual observations, not further execution of an aborted Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberLimits
open Values Objects


open Intl.NumberLimits

def effectiveChoices : Decisions
  | .decimal,.boundary | .negative,.boundary => true
  | _,_ => false

/-- The same positive integer as a decimal and hexadecimal string
does not have the same effective overflow decision in this observation. -/
theorem spellingMatters (f : Nat → Bool) :
    effectiveChoices ≠ forMagnitude f := by
  intro all
  have dec := congrArg (fun p : Decisions => p .decimal .boundary) all
  have hex := congrArg (fun p : Decisions => p .hex .boundary) all
  exact Bool.noConfusion (dec.trans hex.symm)

structure FirstFailure (p : Program) (d : Renderer) : Prop where
  directPositive : Compare d (.exact false p.decimal.high) false false
  directNegative : Compare d (.exact true p.decimal.high) true false
  largeDecimal : Line p d effectiveChoices .decimal .boundary
  nearDecimal : Line p d effectiveChoices .decimal .below
  negativeLarge : Line p d effectiveChoices .negative .boundary
  negativeNear : Line p d effectiveChoices .negative .below
  hexInput : p.convert effectiveChoices .hex .boundary = some (.exact false midpoint)
  hexComparison : d (.exact false midpoint) ≠ d (.infinity false)
  fails : ¬Line p d effectiveChoices .hex .boundary
  stops : ¬Observed p d effectiveChoices

theorem firstFailure {p} (envelope : Passed p) {d} (sep : Distinct d) :
    FirstFailure p d := by
  have direct := (envelope.diagnostic _ sep).bigints
  have test (r s) := (line_iff envelope.values d effectiveChoices r s).trans
    (holds_iff sep effectiveChoices r s)
  have mismatch : ¬Line p d effectiveChoices .hex .boundary :=
    fun ok => Bool.noConfusion ((test _ _).mp ok)
  exact ⟨direct false,direct true,(test ..).mpr rfl,(test ..).mpr rfl,(test ..).mpr rfl,
    (test ..).mpr rfl,translates envelope.values effectiveChoices .hex .boundary,
    sep _ .boundary,mismatch,fun all => mismatch (all.2 .hex .boundary)⟩

theorem each {p} (ok : Passed p) {d} (sep : Distinct d) (r : Spelling) (s : Side) :
    Line p d effectiveChoices r s ↔ r = .decimal ∨ r = .negative ∨ s = .below := by
  rw [line_iff ok.values,holds_iff sep]
  cases r <;> cases s <;> decide

def ObservedDifference (mode : Bool) (effective : String) :=
  Pass mode effective ∧
  ∃ header body ts p, effective = script mode (header ++ body) ∧ headerOK header = true ∧
    lexAll body = .ok ts ∧ parse ts = some p ∧ Passed p ∧
    (∀ d, Distinct d → FirstFailure p d) ∧
    (∀ d, Distinct d → ∀ r s, Line p d effectiveChoices r s ↔
      r = .decimal ∨ r = .negative ∨ s = .below) ∧
    (∀ f, effectiveChoices ≠ forMagnitude f)

theorem observedBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : ObservedDifference mode (script mode src) :=
  ⟨passBoth bind comment lex read done mode,_,_,_,_,
    congrArg (script mode) bind,comment,lex,read,verified done,
    fun _ sep => firstFailure (verified done) sep,fun _ sep => each (verified done) sep,
    spellingMatters⟩

end JsProof.Test262.IntlNumberLimits
