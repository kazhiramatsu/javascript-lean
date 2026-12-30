import Test262TemporalDisplayRoundSyntax

/-!
Bind receiver references and both constants to their actual declarations.
Accept only literal assertion messages and check every token after the last call.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayRound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live Ready Caught)
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Entries Bag Pristine Seen)
open TemporalStringPrecision (Query Saved Observed Bound bound site)
open Objects.Temporal.Options (Field Measure Step)
open Objects.Temporal.DisplayRound
open TemporalDisplayPlural (Built build str)
open TemporalDisplayUnits (Context)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open GeneratorMeta (key V ascii)
open Rounding (Mode)
variable {v : Payload} {s x y : Text} {xs : List Text} {f : Family}
variable {S : Type} {r : Realm} {fn i j k m a : ObjectId} {w t z h : World S}
variable {strict : Bool} {b : Bag} {n : Nat} {mode : Mode}

namespace Read

def binding : Reader (String × Input) := fun ts => do
  let (id,t) ← word (← take [.word "const"] ts)
  guard (["instance","plainTime","instant","plainDateTime","zonedDateTime","start","end"].contains id)
  let (x,t) ← TemporalConstruct.construct (← take [.eq] t)
  return ((id,x),← take [.semi] t)

def bag (id : String) : Reader Bag := fun ts => do
  let (entries,t) ← TemporalStringPrecision.entries [] 8
    (← take [.word id,.dot,.word "toString",.lp,.lc] ts)
  return (.literal entries,← take [.rp,.comma] t)

def range (id : String) : Reader Row := fun ts => do
  let t ← arrow (← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,
    .lp,.rp] ts)
  let (b,t) ← bag id t
  let (_,t) ← string t
  return ((b,.fail),← take [.rp,.semi] t)

def reference : Reader Expect := fun ts => do
  if let some t := take [.word "roundedUp"] ts then return (.up,t)
  if let some t := take [.word "roundedDown"] ts then return (.down,t)
  let (s,t) ← string ts
  return (.literal s,t)

def rows (id : String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (b,t) ← bag id (← take [.word "assert",.dot,.word "sameValue",.lp] ts)
    let (ref,t) ← reference t
    let (_,t) ← string (← take [.comma] t)
    return (b,ref)::(← rows id n (← take [.rp,.semi] t))

def body (id : String) (ts : Tokens) : Option Body := do
  if let some t := take [.word "for",.lp,.word "const",.word "roundingMode",.word "of",.lb] ts then
    let (names,t) ← TemporalOptions.Read.strings 10 t
    let (d,t) ← TemporalStringPrecision.value (← take [.rp,.lc,.word "assert",.dot,
      .word "sameValue",.lp,.word id,.dot,.word "toString",.lp,.lc,
      .word "fractionalSecondDigits",.colon] t)
    let (s,t) ← string (← take [.comma,.word "roundingMode",.rc,.rp,.comma] t)
    let [] ← take [.rp,.semi,.rc] t | none
    return .loop names d s
  if let some t := take [.word "const",.word "roundedDown",.eq] ts then
    let (down,t) ← string t
    let (up,t) ← string (← take [.semi,.word "const",.word "roundedUp",.eq] t)
    return .calls (some (down,up)) (← rows id 12 (← take [.semi] t))
  return .calls none (← rows id 12 ts)

end Read

def parse (ts : Tokens) : Option Program := do
  let ((id,x),t) ← Read.binding ts
  if id = "start" then
    let (a,t) ← Read.range id t
    let ((last,y),t) ← Read.binding t
    guard (last = "end")
    let (b,[]) ← Read.range last t | none
    return ⟨⟨id,x,.calls none [a]⟩,some ⟨last,y,.calls none [b]⟩⟩
  return ⟨⟨id,x,← Read.body id t⟩,none⟩

end JsProof.Test262.TemporalDisplayRound
