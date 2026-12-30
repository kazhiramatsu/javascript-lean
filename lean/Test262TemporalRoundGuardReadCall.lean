import Test262TemporalRoundGuardData

/-!
Recognize a single constructor or from binding and consume all the
assertions. Distinguish the empty parameter list, explicit undefined
and the empty options object. Require the matching constructor name.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRoundGuard
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalPrecision (Bag)
open TemporalLex (Reader take word arrow endTest string)
open TemporalInfinity (mark)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll
namespace Parser

def source (ts : Tokens) : Option (Source × Tokens) := do
  if let some (x,t) := TemporalConstruct.construct ts then return (.ctor x,t)
  let (f,t) ← TemporalLex.family ts
  let (raw,t) ← string (← take [.dot,.word "from",.lp] t)
  return (.fromText f raw,← take [.rp] t)

def options (ts : Tokens) : Option (Bag × Tokens) := do
  if let some t := take [.rp] ts then return (.absent,t)
  if let some t := take [.word "undefined",.rp] ts then return (.missing,t)
  let (xs,t) ← TemporalPrecision.Read.entries [] 10 (← take [.lc] ts)
  return (.literal xs,← take [.rp] t)

def call (name : String) (ts : Tokens) : Option (Bag × Tokens) := do
  options (← take [.word name,.dot,.word "round",.lp] ts)

def throws (ts : Tokens) : Option (TemporalTypes.Fault × Tokens) := do
  let (id,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] ts)
  let fault ← match id with
    | "TypeError" => some TemporalTypes.Fault.type
    | "RangeError" => some TemporalTypes.Fault.range
    | _ => none
  return (fault,← arrow (← take [.comma,.lp,.rp] t))

def query (name : String) (f : Family) (ts : Tokens) : Option (Query × Tokens) := do
  if let some t := take [.word "assert",.lp] ts then
    let (b,t) ← call name t
    let t ← take [.word "instanceof",.word "Temporal",.dot,.word f.name] t
    return (⟨b,.instance⟩,← endTest t)
  let (err,t) ← throws ts
  let (b,t) ← call name t
  return (⟨b,.throws err⟩,← endTest t)

def queries (name : String) (f : Family) : Nat → Tokens → Option (List Query)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (q,t) ← query name f ts
    return q :: (← queries name f n t)

end Parser

end JsProof.Test262.TemporalRoundGuard
