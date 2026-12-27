import Test262CopyInputs

/-! Setup bindings and observed projections. Names used as string values
in an operation are distinct from IdentifierName in a literal definition. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.CopyScripts.Parser
open Values Assignments.Parser

private def propertyName : Reader Name
  | .word "Symbol" :: .lp :: .text description :: .rp :: tail =>
    some (.fresh description,tail)
  | .word "symbol" :: tail => some (.namedSymbol,tail)
  | .text s :: tail => if safe s then some (.text s,tail) else none
  | .decimal n :: tail => if n < 10 then some (.text [48+n],tail) else none
  | _ => none

private def binding : Reader Setup
  | .word "getterCallCount" :: .gt :: .decimal n :: .semi :: tail => some (.count n,tail)
  | .word "executedGetter" :: .gt :: xs => do
    let (b,.semi :: tail) ← boolean xs | none
    return (.flag b,tail)
  | .word "calls" :: .gt :: .lb :: .rb :: .semi :: tail => some (.log,tail)
  | .word "symbol" :: .gt :: .word "Symbol" :: .lp :: .text s :: .rp :: .semi :: tail =>
    some (.symbol s,tail)
  | .word id :: .gt :: xs => do
    guard (localRecord id)
    let (es,.semi :: tail) ← entries xs | none
    return (.record id es,tail)
  | _ => none

private def init : Reader Setup
  | .word "let" :: xs | .word "var" :: xs => binding xs
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word id :: .comma :: xs => do
    guard (localRecord id)
    let (key,.comma :: more) ← propertyName xs | none
    let (p,.rp :: .semi :: tail) ← descriptor false more | none
    return (.define id key p,tail)
  | .word id :: .lb :: .word "symbol" :: .rb :: .gt :: xs => do
    guard (localRecord id)
    let (lit,.semi :: tail) ← literal xs | none
    return (.store id lit,tail)
  | _ => none

def setup : Nat → Reader (List Setup)
  | _, .word "var" :: .word "callCount" :: .gt :: .decimal 0 :: .semi :: xs => some ([],xs)
  | n+1, xs => do
    let (one,more) ← init xs
    let (others,rest) ← setup n more
    return (one :: others,rest)
  | 0, _ => none

private def owns : Reader Observation
  | .word id :: .dot :: .word "hasOwnProperty" :: .lp :: .text name :: .rp :: xs => do
    guard (observedRecord id && safe name)
    return (.owns id (.text name),xs)
  | .word "Object" :: .dot :: .word "prototype" :: .dot :: .word "hasOwnProperty" ::
    .dot :: .word "call" :: .lp :: .word id :: .comma :: .word "symbol" :: .rp :: xs => do
    guard (observedRecord id)
    return (.owns id .namedSymbol,xs)
  | _ => none

private def observation : Reader Observation
  | .word "Object" :: .dot :: .word "keys" :: .lp :: .word id :: .rp :: .dot ::
    .word "length" :: tail => if observedRecord id then some (.keyCount id,tail) else none
  | .word "executedGetter" :: tail => some (.flag,tail)
  | .word "getterCallCount" :: tail => some (.count,tail)
  | .word "obj" :: .dot :: .word key :: .dot :: .word "toString" :: .lp :: .rp :: tail => do
    let name := Assignments.ascii key
    guard (safe name)
    return (.symbolText name,tail)
  | .word id :: .lb :: .word "symbol" :: .rb :: tail => do
    guard (observedRecord id)
    return (.property id .namedSymbol,tail)
  | xs => do
    if let .word id :: .dot :: .word key :: rest := xs then
      let name := Assignments.ascii key
      if observedRecord id && safe name then return (.property id (.text name),rest)
    owns xs

private def logItems : Nat → Reader (List Literal)
  | 0,_ => none
  | n+1,xs => do
    let (lit,rest) ← literal xs
    match rest with
    | .rb :: tail => return ([lit],tail)
    | .comma :: more =>
      let (items,tail) ← logItems n more
      return (lit :: items,tail)
    | _ => none

def test : Reader Test
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (x,.comma :: more) ← observation xs | none
    let (lit,.rp :: .semi :: tail) ← literal more | none
    return (.same x lit,tail)
  | .word "assert" :: .lp :: .word "Object" :: .dot :: .word "is" :: .lp :: xs => do
    let (x,.comma :: .word id :: .rp :: .rp :: .semi :: tail) ← observation xs | none
    guard (localRecord id)
    return (.identical x id,tail)
  | .word "assert" :: .lp :: xs => do
    let (x,rest) ← owns xs
    match rest with
    | .comma :: .text _ :: .rp :: .semi :: tail | .rp :: .semi :: tail =>
      return (.same x (.flag true),tail)
    | _ => none
  | .word "verifyProperty" :: .lp :: .word "obj" :: .comma :: .text name :: .comma :: xs => do
    guard (safe name)
    let (p,.rp :: .semi :: tail) ← descriptor true xs | none
    return (.verify name p,tail)
  | .word "assert" :: .dot :: .word "compareArray" :: .lp :: .word "calls" ::
    .comma :: .lb :: xs => do
    let (items,.rp :: .semi :: tail) ← logItems xs.length xs | none
    return (.compare items,tail)
  | _ => none

end JsProof.Test262.CopyScripts.Parser
