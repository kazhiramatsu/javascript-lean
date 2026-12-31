import Test262TemporalPartialAccessProgram

/-!
Read the actual getter definitions. Preserve the line terminator restrictions
on throw and on the arrow used by assert.throws.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPartialAccess
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo)
open TemporalPartial (Home)
open Objects.Temporal.Partial (excluded)
variable {S : Type} {base w t u v : World S} {r : Realm} {f : Family} {e : TypeErrorInfo}
  {i j a : ObjectId} {strict : Bool}

open TemporalLex (Reader take word)
abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

def projection : String → Option Now.Kind
  | "plainDateTimeISO" => some .plainDateTime
  | "plainDateISO" => some .plainDate
  | "plainTimeISO" => some .plainTime
  | _ => none

def element (ts : Tokens) : Option (Source × Tokens) := do
  if let some t := take [.word "Temporal",.dot,.word "Now",.dot] ts then
    let (name,t) ← word t
    return (.now (← projection name),← take [.lp,.rp] t)
  let ((f,.fromText x),t) ← TemporalRelations.Parser.source ts | none
  return (.fromText f x,t)

def elements : Nat → Reader (List Source)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb,.semi] ts then return ([],t)
    let (x,t) ← element ts
    let (xs,t) ← elements n (← take [.comma] t)
    return (x::xs,t)

def accessor (field : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "value",.comma,
    .str (ascii field),.comma,.lc,.word "get",.lp,.rp,.lc,.word "throw"] ts
  let ⟨.js (.word "new"),false⟩::t := t | none
  take [.word "Test262Error",.lp,.str (ascii ("should not get " ++ field ++ " property")),
    .rp,.rc,.rc,.rp,.semi] t

def available (s : String) := TemporalRelations.Parser.localId s &&
  !["Object","Test262Error","TypeError","value"].contains s

def parse (ts : Tokens) : Option Program := do
  let ((false,.dateTime,d),t) ← TemporalRelations.Parser.definition ts | none
  let (name,t) ← word (← take [.word "const"] t)
  guard (available d.name && available name)
  let (rows,t) ← elements 18 (← take [.eq,.lb] t)
  let t ← take [.word "for",.lp,.word "const",.word "value",.word "of",.word name,.rp,.lc] t
  let t ← accessor "timeZone" (← accessor "calendar" t)
  let t ← TemporalPartial.assertion d.name t
  let [] ← take [.word "value",.rp,.comma,.str (ascii "throws with temporal object"),
    .rp,.semi,.rc] t | none
  return ⟨d,name,rows⟩

end JsProof.Test262.TemporalPartialAccess
