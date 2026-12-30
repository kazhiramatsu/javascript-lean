import Test262TemporalDisplayPluralLoop

/-!
Read the actual constructor and dense literal. Both the callback parameter and its shorthand field must denote smallestUnit, and the helper must receive the declared array and receiver.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayPlural
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live Ready)
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Bag Pristine)
open TemporalStringPrecision (Query Saved Observed Bound bound site settings)
open Objects.Temporal.Options (Field Measure)
open Objects.Temporal.StringPrecision (Setting printValue displayDuration Printed)
open Resolution (singular plural names)
open GeneratorMeta (key V ascii)
variable {v : Payload} {s x y : Text} {xs : List Text} {f : Family} {u : Measure}
variable {cfg : Setting}
variable {S : Type} {r : Realm} {fn i j k m n off a : ObjectId} {w t z h : World S}
variable {strict : Bool}

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

structure Program where
  receiver : String
  input : Input
  units : List Text
  deriving Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← TemporalOptions.Read.binding ts
  let (xs,t) ← TemporalOptions.Read.strings 11 (← take [.word "const",.word "validUnits",
    .eq,.lb] t)
  let t ← arrow (← take [.semi,.word "TemporalHelpers",.dot,.word "checkPluralUnitsAccepted",
    .lp,.lp,.word "smallestUnit",.rp] t)
  let [] ← take [.word x.name,.dot,.word "toString",.lp,.lc,.word "smallestUnit",.rc,.rp,
    .comma,.word "validUnits",.rp,.semi] t | none
  return ⟨x.name,x.input,xs⟩

def supported (f : Family) :=
  decide (f = .duration ∨ f = .instant ∨ f = .time ∨ f = .dateTime ∨ f = .zonedDateTime)

def check (p : Program) :=
  supported p.input.family && (site p.input.family).target.admitted &&
    decide (0 < p.units.length ∧ (p.units.map str).length ≤ Arrays.maxLength) &&
    p.input.evaluate.any fun v => p.units.all (valid v)

end JsProof.Test262.TemporalDisplayPlural
