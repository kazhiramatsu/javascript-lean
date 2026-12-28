import Test262TemporalRoundLex

/-!
Keep both expected bindings distinct. The body of forEach uses the
inner expected value. The declaration being iterated remains the
outer expected array. Only the three admitted observation forms may
follow the call, including the complete diagnostic template.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.TemporalRound
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open TemporalOptions (Clean Visible fieldKey)
open TemporalConstruct (Input Literal)
open Rounding (Mode)
open GeneratorMeta (V key ascii unpack guarded)
open Values (Text)

open TemporalLex (take word string arrow Reader)
open TemporalInfinity (mark)
namespace Parser

def forEach (ts : Tokens) : Option Tokens := do
  let t ← take [.word "expected",.dot,.word "forEach",.lp,.lp,.lb,.word "smallestUnit",
    .comma,.word "expected",.rb,.rp] ts
  take [.lc] (← arrow t)

def operation (ts : Tokens) : Option Tokens :=
  take [.word "instance",.dot,.word "round",.lp,.lc,.word "smallestUnit",.comma,
    .word "roundingMode",.rc,.rp] ts

def endCallback (ts : Tokens) : Option Unit := do
  let label := mark "rounds to ${smallestUnit} (roundingMode = ${roundingMode})"
  let [] ← take [.comma,.word label,.rp,.semi,.rc,.rp,.semi] ts | none
  return ()

def time (dt : Bool) (ts : Tokens) : Option View := do
  let t ← take [.word "const",.lb] ts
  let t ← if dt then take [.word "y",.comma,.word "mon",.comma,.word "mc",.comma,.word "d",.comma] t
    else some t
  let t ← take [.word "h"] t
  let t ← if dt then take [.eq,.number 0] t else some t
  let t ← take [.comma,.word "min",.eq,.number 0,.comma,.word "s",.eq,.number 0,
    .comma,.word "ms",.eq,.number 0,.comma,.word "#micro",.eq,.number 0,
    .comma,.word "ns",.eq,.number 0,.rb,.eq,.word "expected",.semi] t
  let method := if dt then "assertPlainDateTime" else "assertPlainTime"
  let t ← operation (← take [.word "TemporalHelpers",.dot,.word method,.lp] t)
  let t ← if dt then take [.comma,.word "y",.comma,.word "mon",.comma,.word "mc",.comma,.word "d"] t
    else some t
  endCallback (← take [.comma,.word "h",.comma,.word "min",.comma,.word "s",.comma,
    .word "ms",.comma,.word "#micro",.comma,.word "ns"] t)
  return if dt then .dateTime else .time

def callback (ts : Tokens) : Option View := do
  let t ← forEach ts
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp] t then
    endCallback (← take [.dot,.word "epochNanoseconds",.comma,.word "expected"] (← operation t))
    return .epoch
  time true t <|> time false t

def scriptBody (ts : Tokens) : Option Program := do
  let (x,t) ← TemporalConstruct.construct (← take [.word "const",.word "instance",.eq] ts)
  let (cases,t) ← rows 17 (← take [.semi,.word "const",.word "expected",.eq,.lb] t)
  let (m,t) ← string (← take [.word "const",.word "roundingMode",.eq] t)
  let shape ← callback (← take [.semi] t)
  return ⟨x,cases,m,shape⟩

end Parser

abbrev parse := Parser.scriptBody

end JsProof.Test262.TemporalRound
