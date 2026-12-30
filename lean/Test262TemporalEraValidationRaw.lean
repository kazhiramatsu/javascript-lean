import ObjectTemporalEraValidationProof
import Test262TemporalMonthCapArray
import Test262TemporalTypesError
import ObjectStringCase
import ObjectHasInstance

/-!
One structured input drives field preparation and literal property
order. A missing clock denotes midnight. The other date-time requests
supply 12:34, with an explicit UTC zone on ZonedDateTime.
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

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

inductive Style where
  | mixed
  | empty
  | xyz (year : Bool)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Row where
  system : Civil.System
  era : String
  deriving Repr, Lean.ToExpr, DecidableEq

structure Scenario where
  family : Family
  style : Style
  deriving Lean.ToExpr, DecidableEq, Repr

structure Program where
  scenario : Scenario
  supported : List Row
  other : List Row
  deriving Lean.ToExpr

def site (g : Scenario) : Site := ⟨g.family,.fromString⟩

def lowerText (a : Row) := Strings.Casing.transform .lower (ascii a.era)

def lower (a : Row) := String.ofList ((lowerText a).map Char.ofNat)

def rowFields (a : Row) : Enumerate.Fields :=
  [(ascii "calendar",str a.system.name),(ascii "era",str a.era)]

def request (g : Scenario) (a : Row) (converted : Bool) : Request :=
  let day := if g.family = .yearMonth then none else some 1
  let f : Fields := {month := some 1,day}
  match g.style with
  | .mixed => ⟨a.system,g.family,{ f with era := some (if converted then lower a else a.era), eraYear := some 1 },{}⟩
  | .empty => ⟨a.system,g.family,{ f with year := some 2000,era := some "" },{}⟩
  | .xyz year => ⟨a.system,g.family,{ f with year := if year then some 2025 else none, era := some "xyz",eraYear := some 2025 },CalendarYear.clock⟩

def zone (f : Family) : Enumerate.Fields :=
  if f = .zonedDateTime then [(ascii "timeZone",str "UTC")] else []

def clock (f : Family) : Enumerate.Fields :=
  if f = .zonedDateTime ∨ f = .dateTime then
    [(ascii "hour",numeric 12),(ascii "minute",numeric 34)]
  else []

def arguments (g : Scenario) (a : Row) (converted : Bool) : Enumerate.Fields :=
  let f := (request g a converted).input
  let names := [(ascii "calendar",str a.system.name)]
  let era := present "era" f.era str ++ present "eraYear" f.eraYear numeric
  let date := TemporalLunarDelta.dateFields f
  match g.style with
  | .mixed => names ++ era ++ date ++ zone g.family
  | .empty => date ++ era ++ zone g.family ++ names
  | .xyz _ => date ++ clock g.family ++ zone g.family ++ era ++ names

end JsProof.Test262.TemporalEraValidation
