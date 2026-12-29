import Test262TemporalFaultSyntax

/-!
Only data properties with primitive values are accepted. An arrow
must be a single call expression with no line break before the arrow.
All trials in a Script use the same method, family and calendar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1300000
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalFault
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Realm Live)
open TemporalTypes (Part Atom)

namespace Parser
open TemporalLex (take word name endTest)

def before (ts : Tokens) : Option (Civil.Fault.Class × Tokens) := do
  let (error,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] ts)
  let fault ← match error with
    | "TypeError" => some Civil.Fault.Class.missing
    | "RangeError" => some Civil.Fault.Class.invalid
    | _ => none
  return (fault,← TemporalLex.arrow (← take [.comma,.lp,.rp] t))

def after (ts : Tokens) : Option (Bool × Tokens) := do
  if let some t := take [.rp] ts then return (false,← endTest t)
  let (value,t) ← name (← take [.comma,.lc,.word "overflow",.colon] ts)
  guard (value = "reject")
  return (true,← endTest (← take [.rc,.rp] t))

def direct (ts : Tokens) : Option ((Params × Trial) × Tokens) := do
  let (expected,t) ← before ts
  let ((p,b),t) ← factory t
  let (reject,t) ← after t
  return ((p,⟨b,reject,expected⟩),t)

def next (p : Params) (method : Bool) (ts : Tokens) : Option (Trial × Tokens) := do
  if !method then
    let ((q,a),t) ← direct ts
    guard (p.kind = q.kind ∧ p.system = q.system)
    return (a,t)
  let (expected,t) ← before ts
  let (b,t) ← bag (← take [.word (receiver p.kind),.dot,.word "with",.lp] t)
  let (reject,t) ← after t
  return (⟨b,reject,expected⟩,t)

def trials (p : Params) (method : Bool) : Nat → Tokens → Option (List Trial)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (a,t) ← next p method ts
    return a :: (← trials p method fuel t)

end Parser

def parse (ts : Tokens) : Option Program := do
  if let some t := TemporalLex.take [.word "const"] ts then
    let (id,t) ← TemporalLex.word t
    let ((p,b),t) ← Parser.factory (← TemporalLex.take [.eq] t)
    guard (id = receiver p.kind)
    let xs ← Parser.trials p true 32 (← TemporalLex.take [.rp,.semi] t)
    guard (!xs.isEmpty)
    return ⟨p,some b,xs⟩
  let ((p,a),t) ← Parser.direct ts
  return ⟨p,none,a :: (← Parser.trials p false 31 t)⟩

end JsProof.Test262.TemporalFault
