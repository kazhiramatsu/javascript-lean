import Test262TemporalISOResolutionRun

/-!
One family per script. Preserve every assertion and its explicit constructor. Accept either no second argument or a literal with only overflow set to reject.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalISOResolution
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom Stored)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan reads)
open FieldOrder (parseCode Code)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll
open TemporalLex (take family string endTest)

namespace Read

def policy (ts : Tokens) : Option (Bool × Tokens) := do
  if let some t := take [.rp] ts then return (false,t)
  let (v,t) ← string (← take [.comma,.lc,.word "overflow",.colon] ts)
  guard (v = ascii "reject")
  return (true,← take [.rc,.rp] t)

def trial (ts : Tokens) : Option ((Family × Trial) × Tokens) := do
  let (expected,t) ← TemporalTypes.Read.start ts
  let (f,t) ← family t
  let (xs,t) ← TemporalTypes.Read.literal (← take [.dot,.word "from",.lp] t)
  let (reject,t) ← policy t
  return ((f,⟨xs,reject,expected⟩),← endTest t)

def more (f : Family) : Nat → Tokens → Option (List Trial)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let ((g,t),rest) ← trial ts
    guard (f = g)
    return t :: (← more f n rest)

end Read

def parse (ts : Tokens) : Option Program := do
  let ((f,t),rest) ← Read.trial ts
  return ⟨f,t :: (← Read.more f 32 rest)⟩

end JsProof.Test262.TemporalISOResolution
