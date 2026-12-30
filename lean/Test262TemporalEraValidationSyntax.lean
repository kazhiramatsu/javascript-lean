import Test262TemporalEraValidationRecords

/-!
Both arrays are initialized before forEach invokes the first
callback. Error constructor, year presence and treatment of era-less
calendars are part of the grammar.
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

def fault (s : Style) : Fault := if s = .empty then .type else .range

def closeLoop (t : Tokens) := take [.rc,.rp,.semi] t

def failure (s : Style) (ts : Tokens) : Option (Scenario × Tokens) := do
  let err := if fault s = .type then "TypeError" else "RangeError"
  let (f,t) ← fromCall (← pre err (← enter withEras ts))
  let msg := if s = .empty then "missing eraYear with era present in calendar ${calendar}"
    else "xyz is not a valid era in calendar ${calendar}"
  let g := Scenario.mk f s
  let t ← take [.comma,.word (mark msg),.rp,.semi] (← bag g t)
  return (g,← closeLoop t)

def success (g : Scenario) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "result",.eq] (← enter withoutEras ts)
  let (f,t) ← fromCall t
  guard (g.family = f)
  let t ← take [.semi] (← bag g t)
  closeLoop (← same "result" f "era should be ignored for calendar ${calendar}" false t)

def each (s : Style) (ts : Tokens) : Option Program := do
  let (a,t) ← list false withEras ts
  if s = .xyz false then
    let (g,[]) ← failure s t | none
    return ⟨g,a,[]⟩
  let (b,t) ← list false withoutEras t
  let (g,t) ← failure s t
  let [] ← success g t | none
  return ⟨g,a,b⟩

def parse (ts : Tokens) :=
  mixed ts <|> each .empty ts <|> each (.xyz true) ts <|> each (.xyz false) ts

end JsProof.Test262.TemporalEraValidation
