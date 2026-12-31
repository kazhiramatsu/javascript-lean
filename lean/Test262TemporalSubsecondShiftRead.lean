import Test262TemporalSubsecondShiftRun
import Test262TemporalWide

/-!
Read eight safe-constant operations and two groups of six using the large Number. Require all twenty to use the same method and the appropriate receiver. Consume the full expected BigInt or helper fields.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubsecondShift
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.SubsecondShift
open TemporalInvalid (Realm Site Live)
open TemporalDurationString (Ambient Expect agree Observed Stored Make allocate make_duration)
open TemporalDurationTables (site)
open TemporalTypes (Bag Part Clean durationKeys)
open TemporalBuiltin (Resolved resolved ValueSlot PrototypeSlot)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (HasSlot)
open TemporalLex (take Reader word arrow)
open TemporalHelpers (Helper)


abbrev Tokens := TemporalLex.Tokens
def lexAll := TemporalWide.lexAll

namespace Read

def scale : Reader Scale := fun ts => do
  let (u,t) ← word ts
  match u with
  | "seconds" => return (.sec,t)
  | "milliseconds" => return (.milli,t)
  | "microseconds" => return (.micro,t)
  | "nanoseconds" => return (.nano,t)
  | _ => none

def amount : Reader Amount := fun ts => do
  if let some t := take [.word "Number",.dot] ts then
    let (k,t) ← word t
    guard (k = name true ∨ k = name false)
    return (.safe (k == name true),t)
  let neg := take [.minus] ts
  return (.localValue neg.isSome,← take [.word "bigNumber"] (neg.getD ts))

def call (f : Family) (late sub : Bool) : Reader Term := fun ts => do
  let t ← take [.word (binding f late),.dot,.word (if sub then "subtract" else "add"),.lp,
    .word "Temporal",.dot,.word "Duration",.dot,.word "from",.lp,.lc] ts
  let (k,t) ← scale t
  let (n,t) ← amount (← take [.colon] t)
  return (⟨k,n⟩,← take [.rc,.rp,.rp] t)

def helper : Family → Option Helper
  | .time => some .time
  | .dateTime => some .dateTime
  | _ => none

def query (f : Family) (late sub : Bool) : Reader Query := fun ts => do
  if let some t := take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",
      .comma,.lp,.rp] ts then
    let (term,t) ← call f late sub (← arrow t)
    return (⟨term,none⟩,← take [.rp,.semi] t)
  if let some h := helper f then
    let t ← take [.word "TemporalHelpers",.dot,.word h.name,.lp] ts
    let (term,t) ← call f late sub t
    let (fields,t) ← TemporalText.Read.many h.arity t
    return (⟨term,some (.fields h fields)⟩,← take [.rp,.semi] t)
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (term,t) ← call f late sub t
  let (.big n,t) ← TemporalConstruct.literal (← take [.dot,.word "epochNanoseconds",.comma] t) | none
  return (⟨term,some (.epoch n)⟩,← take [.rp,.semi] t)

def many (f : Family) (late sub : Bool) : Nat → Reader (List Query)
  | 0 => fun t => some ([],t)
  | n+1 => fun ts => do
    let (x,t) ← query f late sub ts
    let (xs,t) ← many f late sub n t
    return (x::xs,t)

def receiver (late : Bool) : Reader Input := fun ts => do
  let (id,t) ← word (← take [.word "const"] ts)
  let (x,t) ← TemporalConstruct.construct (← take [.eq] t)
  guard (id = binding x.family late)
  return (x,← take [.semi] t)

def steps (x : Input) (sub : Bool) (ts : Tokens) : Option Program := do
  let (first,t) ← many x.family false sub 8 ts
  let ⟨.js (.number n),_⟩::t ← take [.word "const",.word "bigNumber",.eq] t | none
  let (middle,t) ← many x.family false sub 6 (← take [.semi] t)
  let (y,t) ← receiver true t
  let (last,[]) ← many x.family true sub 6 t | none
  return ⟨x,y,sub,n,first,middle,last⟩

end Read

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← Read.receiver false ts
  Read.steps x false t <|> Read.steps x true t

end JsProof.Test262.TemporalSubsecondShift
