import Test262TemporalStringSeriesData

/-!
A scan proposes the family and operation. Each constructor and every
call site must then use the chosen names, the correct argument order,
and a receiver bound by the program.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalZoneBag (Kind)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.StringSeries (Point family equal difference Parsed)
open ZoneString (Zone label)
open TemporalLex (Reader take word string arrow)
open TemporalText.Read (expected many)
open TemporalInfinity (mark)

abbrev Tokens := TemporalLex.Tokens

def lexAll := TemporalRound.lexAll

namespace Parser

def zoned : Tokens → Option Bool
  | [] => none
  | ⟨.js (.word "Temporal"),_⟩::⟨.js .dot,_⟩::⟨.js (.word "ZonedDateTime"),_⟩::_ => some true
  | ⟨.js (.word "Temporal"),_⟩::⟨.js .dot,_⟩::⟨.js (.word "Instant"),_⟩::_ => some false
  | _::t => zoned t

def names := ["instance","datetime","epoch","hourBefore"]

def outputs := ["result","result1","result2","result3","result4","result5","result6","result7","result8"]

def anchor (s : Signature) (raw : Option Text) (ts : Tokens) : Option (Anchor × Tokens) := do
  let (id,t) ← word (← take [.word "const"] ts)
  guard (names.contains id)
  let t ← take [.eq,.word "new",.word "Temporal",.dot,.word s.site.family.name,.lp] t
  let (.big n,t) ← TemporalConstruct.literal t | none
  if !s.zoned then
    guard raw.isNone
    return (⟨id,⟨n,none⟩⟩,← take [.rp,.semi] t)
  let t ← take [.comma] t
  let (zone,t) ← match raw with
    | some z => do pure (z,← take [.word "timeZone"] t)
    | none => string t
  let some (.valid z) := ZoneString.identifier zone | none
  guard (label z = zone)
  return (⟨id,⟨n,z⟩⟩,← take [.rp,.semi] t)

def initial (s : Signature) (ts : Tokens) : Option (List Anchor × Tokens) := do
  if s.op = .create then return ([],ts)
  if let some t := take [.word "const",.word "timeZone",.eq] ts then
    let (z,t) ← string t
    let (a,t) ← anchor s (some z) (← take [.semi] t)
    return ([a],t)
  let (a,t) ← anchor s none ts
  if let some (b,u) := anchor s none t then return ([a,b],u)
  return ([a],t)

def options (ts : Tokens) : Option (Policy × Tokens) := do
  if let some u := take [.rp] ts then return (.omitted,u)
  let (v,t) ← string (← take [.comma,.lc,.word "offset",.colon] ts)
  let t ← take [.rc,.rp] t
  if v = ascii "ignore" then return (.ignore,t)
  guard (v = ascii "reject")
  return (.reject,t)

structure Call where
  peer : String
  later : Bool := false
  policy : Policy := .omitted

def call (s : Signature) (ts : Tokens) : Option (Call × Tokens) := do
  let tail : List Runtime.Lexeme := [.dot,.word s.site.op.name,.lp]
  if s.site.op.proto then
    let (name,t) ← word ts
    guard (names.contains name)
    return (⟨name,false,.omitted⟩,← take (tail ++ [.word "str",.rp]) t)
  let t ← take ([.word "Temporal",.dot,.word s.site.family.name] ++ tail) ts
  if s.op = .create then
    let (pol,u) ← options (← take [.word "str"] t)
    return (⟨"",false,pol⟩,u)
  guard (s.op = .compare)
  let (first,t) ← word t
  let (second,t) ← word (← take [.comma] t)
  let t ← take [.rp] t
  if first = "str" then
    guard (names.contains second)
    return (⟨second,false,.omitted⟩,t)
  guard (names.contains first && second == "str")
  return (⟨first,true,.omitted⟩,t)

end Parser

end JsProof.Test262.TemporalStringSeries
