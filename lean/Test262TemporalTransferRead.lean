import Test262TemporalTransferSyntax

/-!
Every receiver is declared once. Distinguish literal options from
shorthand uses of a binding, enforce block scopes and reject reassignment
of a constant. Only a bound primitive can appear in a template message.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTransfer
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Transfer (Method classify epoch ready suffix six)
open Objects.Temporal.ZoneString (Zone Verdict label)
open ISO.Bounds (zoneNS)
open GeneratorMeta (V key ascii)
open TemporalZone (Expected Form Action Zones)
open TemporalInvalid (text)

namespace Reader
open TemporalLex (take arrow string)
open TemporalZone.Read (items expected)

def prefixCall (m : Method) (ts : Tokens) : Option Tokens := do
  match m with
  | .construct n =>
    let t ← take [.word "new",.word "Temporal",.dot,.word "ZonedDateTime",.lp] ts
    let (.big k,t) ← TemporalConstruct.literal t | none
    guard (k = n)
    take [.comma] t
  | _ => take [.word "instance",.dot,.word m.name,.lp] ts

def argument (m : Method) (ts : Tokens) : Option Tokens := do
  let t ← prefixCall m ts
  if m == .format then take [.lc,.word "timeZone",.rc,.rp] t
  else take [.word "timeZone",.rp] t

def assertion (m : Method) (bound : Bool) (name : String) (ts : Tokens) :
    Option (Action × Tokens) := do
  let t ← take [.semi,.word "assert",.dot,.word "sameValue",.lp,.word name,.dot] ts
  let t ← if m == .format then take [.word "slice",.lp,.minus,.number 6,.rp,.comma] t
    else take [.word "timeZoneId",.comma] t
  let (e,t) ← expected t
  if !bound then
    let .literal _ := e | none
    return (.observed name e,← TemporalLex.endTest t)
  let t ← TemporalInvalid.message 0 (← take [.comma] t)
  return (.observed name e,← take [.rp,.semi] t)

def body (m : Method) (name : String) (ts : Tokens) : Option (Action × Tokens) := do
  if let some (block,t) := TemporalInvalid.Read.beginAssert ts then
    let u ← argument m t
    return (.raises,← TemporalInvalid.Read.endAssert block 0 u)
  let t ← take [.word "const",.word name,.eq] ts
  assertion m true name (← argument m t)

def iter (m : Method) (xs : List Text) (ts : Tokens) : Option (Block × Tokens) := do
  let t ← take [.dot,.word "forEach",.lp,.lp,.word "timeZone",.rp] ts
  let (a,t) ← body m "result" (← take [.lc] (← arrow t))
  return (⟨.each,xs,a⟩,← take [.rc,.rp,.semi] t)

def array (m : Method) (ts : Tokens) : Option (Block × Tokens) := do
  let loop := take [.word "for",.lp,.word "const",.word "timeZone",.word "of"] ts
  let (xs,t) ← items 128 (← take [.lb] (loop.getD ts))
  if loop.isSome then
    let (a,t) ← body m "result" (← take [.rp,.lc] t)
    return (⟨.forOf,xs,a⟩,← take [.rc] t)
  iter m xs t

def named (m : Method) (name : String) (ts : Tokens) : Option (Block × Tokens) := do
  let (v,t) ← string (← take [.word "timeZone",.eq] ts)
  let (a,t) ← body m name (← take [.semi] t)
  return (⟨.standalone,[v],a⟩,t)

def more (m : Method) : List String → Tokens → Option (List Block)
  | _,[] => some []
  | [],_ => none
  | x::xs,ts => do
    let (b,t) ← named m x ts
    return b::(← more m xs t)

def inlineFormat (name : String) (ts : Tokens) : Option (Block × Tokens) := do
  let t ← prefixCall .format (← take [.word "const",.word name,.eq] ts)
  let (value,t) ← string (← take [.lc,.word "timeZone",.colon] t)
  let (a,t) ← assertion .format false name (← take [.rc,.rp] t)
  return (⟨.standalone,[value],a⟩,t)

def content (m : Method) (ts : Tokens) : Option (List Block) := do
  if let some (a,[]) := array m ts then return [a]
  if m == .format then
    if let some (a,t) := inlineFormat "result1" ts then
      let (b,[]) ← inlineFormat "result2" t | none
      return [a,b]
  let mutating := take [.word "let"] ts
  let (a,t) ← named m "result" (← if mutating.isSome then mutating else take [.word "const"] ts)
  if t.isEmpty then return [a]
  guard mutating.isSome
  if let some (b,u) := array m t then
    let .raises := a.action | none
    let .raises := b.action | none
    return a::b::(← more m ["result1","result2","result3","result4","result5"] u)
  let (b,[]) ← named m "result" t | none
  let .raises := b.action | none
  return [a,b]

def program (ts : Tokens) (m : Method) : Option Program := do
  let start := take [.word "const",.word "invalidStrings",.eq,.lb] ts
  let (xs,t) ← match start with
    | some t => do
      let (xs,t) ← items 128 t
      pure (xs,← take [.semi] t)
    | none => some ([],ts)
  let (source,t) ← if m.constructor then some (none,t) else do
    let (inst,u) ← TemporalConstruct.construct (← take [.word "const",.word "instance",.eq] t)
    guard (inst.family = m.owner)
    pure (some inst,← take [.semi] u)
  if start.isSome then
    let (block,[]) ← iter m xs (← take [.word "invalidStrings"] t) | none
    return ⟨m,source,[block]⟩
  return ⟨m,source,← content m t⟩

end Reader

def parse (ts : Tokens) : Option Program :=
  [Method.instant,.date,.dateTime,.replace,.format,.construct 0].findSome? (Reader.program ts)

end JsProof.Test262.TemporalTransfer
