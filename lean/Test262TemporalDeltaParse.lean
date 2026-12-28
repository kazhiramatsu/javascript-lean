import Test262TemporalDeltaProgram

/-!
Read each row and the two fully specified callback bodies.
The arrow parameter names shadow no constructor binding. Bind each
comparison to its own destructuring pattern, including the defaults
and the micro sign in both the definition and the corresponding use.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.TemporalDelta
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open TemporalOptions (Clean)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created Args Settings)
open Rounding (Mode)
open GeneratorMeta (V key ascii unpack guarded)
open Values (Text)

abbrev Tokens := TemporalRound.Tokens
abbrev lexAll := TemporalRound.lexAll
open TemporalLex (take word string arrow Reader)
open TemporalInfinity (mark)
namespace Parser

def row (ts : Tokens) : Option (Row × Tokens) := do
  let (u,t) ← string (← take [.lb] ts)
  let (x,t) ← TemporalRound.Parser.fields (← take [.comma] t)
  let (y,t) ← TemporalRound.Parser.fields (← take [.comma] t)
  return (⟨u,x,y⟩,← take [.rb] t)

def rows : Nat → Reader (List Row)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb,.semi] ts then return ([],t)
    let (x,t) ← row ts
    if let some t := take [.rb,.semi] t then return ([x],t)
    let (xs,t) ← rows n (← take [.comma] t)
    return (x::xs,t)

def bindings (ts : Tokens) : Option Tokens := do
  let t ← take [.word "expected",.dot,.word "forEach",.lp,.lp,.lb,.word "smallestUnit",
    .comma,.word "expectedPositive",.comma,.word "expectedNegative",.rb,.rp] ts
  let t ← take [.lc] (← arrow t)
  let t ← take [.word "const",.lb,.word "py",.comma,.word "pm",.eq,.number 0,
    .comma,.word "pw",.eq,.number 0,.comma,.word "pd",.eq,.number 0,
    .comma,.word "ph",.eq,.number 0,.comma,.word "pmin",.eq,.number 0,
    .comma,.word "ps",.eq,.number 0,.comma,.word "pms",.eq,.number 0,
    .comma,.word "#pMicro",.eq,.number 0,.comma,.word "pns",.eq,.number 0,
    .rb,.eq,.word "expectedPositive",.semi] t
  take [.word "const",.lb,.word "ny",.comma,.word "nm",.eq,.number 0,
    .comma,.word "nw",.eq,.number 0,.comma,.word "nd",.eq,.number 0,
    .comma,.word "nh",.eq,.number 0,.comma,.word "nmin",.eq,.number 0,
    .comma,.word "ns",.eq,.number 0,.comma,.word "nms",.eq,.number 0,
    .comma,.word "#nMicro",.eq,.number 0,.comma,.word "nns",.eq,.number 0,
    .rb,.eq,.word "expectedNegative",.semi] t

def arguments (since hours pos : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "TemporalHelpers",.dot,.word "assertDuration",.lp] ts
  let fromName := if since == pos then "later" else "earlier"
  let toName := if since == pos then "earlier" else "later"
  let op := if since then "since" else "until"
  let t ← take [.word fromName,.dot,.word op,.lp,.word toName,.comma,.lc] t
  let t ← if hours then take [.word "largestUnit",.comma] t else some t
  take [.word "smallestUnit",.comma,.word "roundingMode",.rc,.rp] t

def assertions (since hours : Bool) (ts : Tokens) : Option Unit := do
  let t ← arguments since hours true ts
  let pos := mark "rounds to ${smallestUnit} (roundingMode = ${roundingMode}, positive case)"
  let t ← take [.comma,.word "py",.comma,.word "pm",.comma,.word "pw",.comma,.word "pd",
    .comma,.word "ph",.comma,.word "pmin",.comma,.word "ps",.comma,.word "pms",
    .comma,.word "#pMicro",.comma,.word "pns",.comma,.word pos,.rp,.semi] t
  let t ← arguments since hours false t
  let neg := mark "rounds to ${smallestUnit} (rounding mode = ${roundingMode}, negative case)"
  let [] ← take [.comma,.word "ny",.comma,.word "nm",.comma,.word "nw",.comma,.word "nd",
    .comma,.word "nh",.comma,.word "nmin",.comma,.word "ns",.comma,.word "nms",
    .comma,.word "#nMicro",.comma,.word "nns",.comma,.word neg,.rp,.semi,.rc,.rp,.semi] t | none
  return ()

def largest (ts : Tokens) : Option (Bool × Tokens) := do
  if let some t := take [.word "const",.word "largestUnit",.eq] ts then
    let (v,t) ← string t
    guard (v = ascii "hours")
    return (true,← take [.semi] t)
  return (false,ts)

def read (ts : Tokens) : Option Program := do
  let (a,t) ← TemporalConstruct.construct (← take [.word "const",.word "earlier",.eq] ts)
  let (b,t) ← TemporalConstruct.construct (← take [.semi,.word "const",.word "later",.eq] t)
  let (xs,t) ← rows 17 (← take [.semi,.word "const",.word "expected",.eq,.lb] t)
  let (id,t) ← string (← take [.word "const",.word "roundingMode",.eq] t)
  let (hours,t) ← largest (← take [.semi] t)
  let t ← bindings t
  if let some _ := assertions true hours t then return ⟨a,b,xs,id,true,hours⟩
  assertions false hours t
  return ⟨a,b,xs,id,false,hours⟩

end Parser
abbrev parse := Parser.read

end JsProof.Test262.TemporalDelta
