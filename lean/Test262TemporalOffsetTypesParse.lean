import Test262TemporalOffsetTypesRealm
import Test262TemporalOffsetTypesRead

/-!
Distinguish the two error predicates and the two argument orders
without interpreting the assertion message as a call description.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOffsetTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Action)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Caught Fault Part)
open TemporalCalendar (Sample Make)
open TemporalRound (Held Created Point)
open GeneratorMeta (V key ascii)
open TemporalZoneTypes (Plain Encoded encoded)

namespace Parser

open TemporalLex (take arrow)
open TemporalInfinity (mark)
open TemporalInfinity.Parser (each done)

def invocation (b : Entry) (later : Bool) (ts : Tokens) : Option Tokens := do
  match b with
  | .relative .compare =>
    take [.word "Temporal",.dot,.word "Duration",.dot,.word "compare",.lp,.word "d1",.comma,
      .word "d2",.comma,.lc,.word "relativeTo",.rc,.rp] ts
  | .relative m =>
    let field := if m = Method.round then "largestUnit" else "unit"
    take [.word "instance",.dot,.word m.site.op.name,.lp,.lc,.word field,.colon,
      .str (action m).unit,.comma,.word "relativeTo",.rc,.rp] ts
  | .zoned .compare =>
    take [.word "Temporal",.dot,.word "ZonedDateTime",.dot,.word "compare",.lp,
      .word (if later then "datetime" else "arg"),.comma,
      .word (if later then "arg" else "datetime"),.rp] ts
  | .zoned .create =>
    take [.word "Temporal",.dot,.word "ZonedDateTime",.dot,.word "from",.lp,.word "arg",.comma,
      .lc,.word "offset",.colon,.word "offsetOption",.rc,.rp] ts
  | .zoned a =>
    take [.word "instance",.dot,.word a.op.name,.lp,.word "arg",.rp] ts

def message : Entry → String
  | .relative .compare => "\"${offset} is not a valid offset string"
  | .relative _ => "\"${offset}\" is not a valid offset string"
  | .zoned .compare => "\"${offset} is not a valid offset string (second argument)"
  | .zoned .create => "\"${String(offset)} is not a valid offset string (with offset option ${offsetOption})"
  | _ => "\"${offset} is not a valid offset string"

def assertion (b : Entry) (later : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "typeof",.lp,.word "offset",.rp,
    .same,.str (ascii "string")] ts
  let t ← if b.nested then
      take [.word "#either",.lp,.word "typeof",.word "offset",.same,.str (ascii "object"),.both,
        .word "offset",.word "#different",.word "null",.rp] t
    else some t
  let t ← take [.word "#choice",.word "RangeError",.colon,.word "TypeError",.comma,.lp,.rp] t
  let t ← invocation b later (← arrow t)
  take [.comma,.word (mark (message b)),.rp,.semi] t

def loop (b : Entry) (ts : Tokens) : Option Tokens := do
  let t ← if b.nested then each "offsetOption" (← take [.word "offsetOptions"] ts) else some ts
  let t ← binding b (← each "offset" (← take [.word "badOffsets"] t))
  let t ← assertion b false t
  let t ← if b = Entry.zoned .compare then assertion b true t else some t
  let t ← done t
  if b.nested then done t else some t

end Parser

def parse (ts : Tokens) : Option Program := do
  let (possible,opts,t) ← Parser.headOf ts
  let t ← TemporalLex.take [.word "const",.word "badOffsets",.eq,.lb] t
  let (xs,t) ← Parser.data 64 t
  let b ← possible.find? (fun b => (Parser.loop b t).any List.isEmpty)
  return ⟨b,xs,opts⟩

end JsProof.Test262.TemporalOffsetTypes
