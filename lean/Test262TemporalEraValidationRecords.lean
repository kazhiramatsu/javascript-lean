import Test262TemporalEraValidationSpelling

/-!
Consume both occurrences of the conversion expression, including
the one interpolated into the success message. Require a throw on the
original spelling before the converted spelling can be tested.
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
open TemporalLex (Reader take arrow family name)
open TemporalInfinity (mark)

def pre (err : String) (ts : Tokens) :=
  (take [.word "assert",.dot,.word "throws",.lp,.word err,.comma,.lp,.rp] ts).bind arrow

def pairArgs (f : Family) (converted : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "calendar",.comma,.word "era"] ts
  let t ← if converted then take [.colon,.word "era",.dot,.word "toLowerCase",.lp,.rp] t else some t
  let t ← take [.comma,.word "eraYear",.colon,.number 1,.comma,
    .word "month",.colon,.number 1,.comma] t
  take (day f ++ utc f ++ [.rc,.rp]) t

def rowName := "calendarsWithCaseInvalidEras"

def mixed (ts : Tokens) : Option Program := do
  let (entries,t) ← list true rowName ts
  let t ← take [.word "for",.lp,.word "const",.lc,.word "calendar",.comma,.word "era",
    .rc,.word "of",.word rowName,.rp,.lc] t
  let (f,t) ← fromCall (← pre "RangeError" t)
  let bad := "'${era}' is not a recognized era in calendar '${calendar}'"
  let t ← take [.comma,.word (mark bad),.comma,.rp,.semi,
    .word "const",.word "dateLowerCaseEra",.eq] (← pairArgs f false t)
  let (f',t) ← fromCall t
  guard (f = f')
  let t ← take [.semi] (← pairArgs f true t)
  let good := "'${era.toLowerCase()}' is an era in calendar '${calendar}'"
  let t ← same "dateLowerCaseEra" f good true t
  let [] ← take [.rc] t | none
  return ⟨⟨f,.mixed⟩,entries,[]⟩

def withEras := "calendarsWithEras"
def withoutEras := "calendarsWithoutEras"

def enter (id : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word id,.dot,.word "forEach",.lp,.lp,.word "calendar",.rp] ts
  take [.lc] (← arrow t)

def bag (g : Scenario) (ts : Tokens) : Option Tokens := do
  let t ← match g.style with
    | .empty => take [.word "year",.colon,.number 2000,.comma] ts
    | .xyz true => take [.word "year",.colon,.number 2025,.comma] ts
    | .xyz false => some ts
    | .mixed => none
  let t ← take ([.word "month",.colon,.number 1,.comma] ++ day g.family) t
  let t ← if g.style = .empty then
    take ([.word "era",.colon,.str [],.comma] ++ utc g.family) t
    else take (time g.family ++ utc g.family ++ [.word "era",.colon,.str (ascii "xyz"),.comma,
      .word "eraYear",.colon,.number 2025,.comma]) t
  take [.word "calendar",.rc,.rp] t

end JsProof.Test262.TemporalEraValidation
