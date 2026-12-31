import Test262FunctionNameMethodScan

/-! Follow the descriptor lookup and expected-name prefixing branches.
The strings used to prefix the assertion arguments come from the input. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameMethod
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameProperty (Name methods symbols Spells)
open FunctionMetadata (Role Label Resolved)
open Objects.RegExpDisplay (Original Render)

def readField (field : String) :=
  take [.word "f",.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,
    .word "target",.comma,.word "methodName",.rp,.dot,.word field,.semi]

def accessor (field : String) (ts : Tokens) : Option (Text × Tokens) := do
  let t ← take (guardPrefix field) (← take [.word "if",.lp] ts)
  let t ← readField field (← take [.rp,.lc] t)
  let (mark,t) ← FunctionNameFor.string (← take [.word "expectedName",.eq] t)
  let t ← take [.plus,.word "expectedName",.semi,.rc,.word "else"] t
  return (mark,t)

def definition (ts : Tokens) : Option (Prefixes × Tokens) := do
  let t ← take [.word "function",.word "testOne",.lp,.word "methodName",.comma,
    .word "expectedName",.rp,.lc,.word "var",.word "f",.semi] ts
  let (g,t) ← accessor "get" t
  let (s,t) ← accessor "set" t
  let t ← readField "value" (← take [.lc] t)
  let t ← FunctionNameAssignment.lhs [.word "f"] (← take [.rc] t)
  return (⟨g,s⟩,← take [.word "expectedName",.rp,.semi,.rc] t)

def questions : List Name → Tokens → Option (List Query × Tokens)
  | [],t => some ([],t)
  | k::ks,t => do
    let t ← take k.value (← take [.word "testOne",.lp] t)
    let (expected,t) ← FunctionNameFor.string (← take [.comma] t)
    let (qs,t) ← questions ks (← take [.rp,.semi] t)
    return (⟨k,expected⟩::qs,t)

def invocation (ts : Tokens) : Option (Plan × Tokens) := do
  let (lead,t) ← FunctionNameFor.string (← take [.word "testMethod",.lp] ts)
  if let some t := take [.rp,.semi] t then return (← resolve lead [] false,t)
  let (header,t) ← FunctionNameFor.string (← take [.comma] t)
  if let some t := take [.rp,.semi] t then return (← resolve lead header false,t)
  return (← resolve lead header true,← take [.comma,.word "true",.rp,.semi] t)

def invocations : Nat → Tokens → Option (List Plan)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (p,t) ← invocation t
    return p::(← invocations n t)

end JsProof.Test262.FunctionNameMethod
