import Test262TemporalRelativeZoneCase

/-!
Parse the constructor calls, optional declaration, exact date and
unit fields, assignments, array callbacks and RangeError assertions.
Only a literal or an interpolation of the bound string is a label.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeZone
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Action Home Operands Entered ReadMethod)
open TemporalInvalid (Realm Live Caught text)
open TemporalRound (Point Held Created)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalZoneBag (Civil Convert)
open ZoneString (Zone Verdict)
open ISO.Bounds (zoneNS)

abbrev Tokens := TemporalLex.Tokens
def lexAll := TemporalRound.lexAll

namespace Read
open TemporalLex (take arrow string)
open TemporalInfinity (mark)
open TemporalInfinity.Parser (each done)
open TemporalZoneBag.Reader (array)

def declaration := take [.word "const",.word "instance",.eq,.word "new",.word "Temporal",
  .dot,.word "Duration",.lp,.number 1,.rp,.semi]

def invocation (m : Method) (ts : Tokens) : Option Tokens := do
  let t ← if m = .compare then
      take [.word "Temporal",.dot,.word "Duration",.dot,.word "compare",.lp,
        .word "new",.word "Temporal",.dot,.word "Duration",.lp,.number 1,.rp,.comma,
        .word "new",.word "Temporal",.dot,.word "Duration",.lp,.rp,.comma,.lc] ts
    else do
      let field := if m = .round then "largestUnit" else "unit"
      let t ← take [.word "instance",.dot,.word m.site.op.name,.lp,.lc,.word field,.colon] ts
      let (unit,t) ← string t
      guard (unit = (action m).unit)
      take [.comma] t
  take [.word "relativeTo",.colon,.lc,.word "year",.colon,.number 2000,.comma,
    .word "month",.colon,.number 5,.comma,.word "day",.colon,.number 2,.comma,
    .word "timeZone",.rc,.rc,.rp] t

def label (ts : Tokens) : Option Tokens := do
  if let some (_,t) := string ts then return t
  take [.word (mark "ISO string ${timeZone} with a sub-minute offset is not a valid time zone")] ts

def statement (m : Method) (ts : Tokens) : Option (Bool × Tokens) := do
  if let some t := take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",
      .comma,.lp,.rp] ts then
    let t ← invocation m (← arrow t)
    return (true,← take [.rp,.semi] (← label (← take [.comma] t)))
  return (false,← take [.semi] (← invocation m ts))

def callback (m : Method) (ts : Tokens) : Option (Bool × Tokens) := do
  let (bad,t) ← statement m (← each "timeZone" ts)
  return (bad,← done t)

def blocks (m : Method) : Nat → Bool → Tokens → Option (List Block)
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,bound,ts => do
    if let some (xs,t) := array ts then
      let (bad,t) ← callback m t
      return ⟨true,xs,bad⟩ :: (← blocks m n bound t)
    let t ← if bound then some ts else take [.word "let"] ts
    let (x,t) ← string (← take [.word "timeZone",.eq] t)
    let (bad,t) ← statement m (← take [.semi] t)
    return ⟨false,[x],bad⟩ :: (← blocks m n true t)

def tailOf (xs : Option (List Text)) (m : Method) (ts : Tokens) : Option Program := do
  if let some data := xs then
    let (bad,[]) ← callback m (← take [.word "invalidStrings"] ts) | none
    return ⟨m,.named data bad⟩
  return ⟨m,.inline (← blocks m 8 false ts)⟩

end Read

def parse (ts : Tokens) : Option Program := do
  let named := TemporalZoneBag.Reader.namedArray ts
  let t := (named.map Prod.snd).getD ts
  let next := Read.tailOf (named.map Prod.fst)
  if let some u := Read.declaration t then return ← next .round u <|> next .total u
  next .compare t

end JsProof.Test262.TemporalRelativeZone
