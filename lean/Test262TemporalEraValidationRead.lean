import Test262TemporalEraValidationSyntax

/-!
The checks require the corresponding failure reason as well as
successful execution on every converted or ignored spelling. A
provider failure alone cannot certify a negative test.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEraValidation
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil EraValidation
open TemporalTypes (TypeErrorInfo Fault)
open TemporalInvalid (Realm Site)
open GeneratorMeta (ascii key str)
open TemporalLunarDelta (numeric present allRead)
open Objects.Intl hiding Request

def failureOK (q : Request) : Fault → Bool
  | .type => unpaired q
  | .range => unknown q

def fixed (g : Scenario) (a : Row) :=
  match g.style with
  | .mixed => TagOrder.ordinary (rowFields a) &&
      decide (lowerText a = ascii (lower a)) &&
      TagOrder.ordinary (arguments g a true) && (evaluate (request g a true)).isSome
  | _ => true

def checkRow (g : Scenario) (enabled : Bool) (a : Row) :=
  TagOrder.ordinary (arguments g a false) &&
    if enabled then
      a.system.eras.supported && failureOK (request g a false) (fault g.style) && fixed g a
    else decide (a.system.eras = .absent) && (evaluate (request g a false)).isSome

def shape (p : Program) :=
  supported p.scenario.family && !p.supported.isEmpty &&
    decide (p.supported.length ≤ Arrays.maxLength ∧ p.other.length ≤ Arrays.maxLength) &&
    decide (p.other.isEmpty = (p.scenario.style == .mixed || p.scenario.style == .xyz false))

def check (p : Program) :=
  shape p && p.supported.all (checkRow p.scenario true) && p.other.all (checkRow p.scenario false)

end JsProof.Test262.TemporalEraValidation
