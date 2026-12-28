import Test262TemporalZoneWrongRows

/-!
Keep the conditional assertion constructor and both substitutions in
the source grammar. A different bound variable, an extra operation, or
an unterminated group cannot be dropped from the certificate.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneWrong
open Objects Objects.Temporal
open Values (Text Datum)
open GeneratorMeta (V ascii)
open TemporalCalendar (Row Cell Make Sample Wrong)
open TemporalZone (Realm Aux)
open TemporalTypes (TypeErrorInfo Fault errors)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalWrong.lexAll

structure Program where
  kind : Now.Kind
  primitive : List Row
  other : List Row
  deriving Lean.ToExpr

def check (p : Program) :=
  decide (p.kind ≠ Now.Kind.instant) && checkRows true p.primitive && checkRows false p.other

namespace Read
open TemporalLex (take arrow)
open TemporalInfinity (mark)

def message (d : Bool) :=
  if d then "${description} does not convert to a valid ISO string"
  else "${description} is not a valid object and does not convert to a string"

def table (d : Bool) (ts : Tokens) : Option (Now.Kind × List Row × Tokens) := do
  let name := if d then "primitiveTests" else "typeErrorTests"
  let t ← take [.word "const",.word name,.eq,.lb] ts
  let (xs,t) ← TemporalCalendar.Parser.rows 24 t
  let t ← take [.word "for",.lp,.word "const",.lb,.word "timeZone",.comma,.word "description",
    .rb,.word "of",.word name,.rp,.lc,.word "assert",.dot,.word "throws",.lp] t
  let t ← if d then
    take [.word "typeof",.word "timeZone",.same,.str (ascii "string"),.word "#choice",
      .word "RangeError",.colon,.word "TypeError"] t
    else take [.word "TypeError"] t
  let t ← arrow (← take [.comma,.lp,.rp] t)
  let (k,t) ← TemporalZone.Read.argument t
  let t ← take [.comma,.word (mark (message d)),.rp,.semi,.rc] t
  return (k,xs,t)
end Read

def parse (ts : Tokens) : Option Program := do
  let (k,xs,t) ← Read.table true ts
  let (k',ys,[]) ← Read.table false t | none
  guard (k = k')
  return ⟨k,xs,ys⟩

end JsProof.Test262.TemporalZoneWrong
