import Test262FunctionScriptLengthTokens

/-! Reads the entire script, including initialization, capture, comparisons and later changes. No ambient entry point is accepted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionScriptLength
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (lengthKey infoName parent fresh capture)

open JsProof.Test262.Runtime (Tokens Lexeme)

def declared (d : Bool) : Tokens → Option (Command × Tokens)
  | ⟨.word "desc",_⟩::⟨.eq,_⟩::ts => do
    let (x,t) ← place (← take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] ts)
    return (.save d x,← take [.comma,.str (ascii "length"),.rp,.semi] t)
  | ⟨.word n,_⟩::⟨.eq,_⟩::ts => do
    let (c,t) ← createdBy ts
    return (.bind d (← binding n) c,← take [.semi] t)
  | _ => none

def defineSlot (ts : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← place (← take [.dot,.word "defineProperty",.lp] ts)
  let ⟨.number n,_⟩::t ← take [.comma,.str (ascii "length"),.comma,.lc,.word "value",.colon] t | none
  let (cfg,t) ← (match t with
    | ⟨.comma,_⟩::⟨.word "configurable",_⟩::⟨.colon,_⟩::⟨.word s,_⟩::ts => do
      guard (s == "true" || s == "false")
      return (some (s == "true"),ts)
    | _ => some (none,t))
  return (.define x n cfg,← take [.rc,.rp,.semi] t)

def command : Tokens → Option (Command × Tokens)
  | ⟨.word "assert",_⟩::ts => do
    let (q,t) ← tested (← take [.dot,.word "sameValue",.lp] ts)
    let (e,t) ← expected (← take [.comma] t)
    return (.test q e,← take [.rp,.semi] t)
  | ⟨.word "function",_⟩::ts => declaration ts
  | ⟨.word "var",_⟩::ts => declared true ts
  | ⟨.word "Object",_⟩::ts => defineSlot ts
  | ⟨.word "delete",_⟩::ts => do
    let (x,t) ← slot ts
    return (.drop x,← take [.semi] t)
  | ts => do
    if let some r := declared false ts then return r
    let (x,t) ← slot ts
    let ⟨.eq,_⟩::⟨.number n,_⟩::⟨.semi,_⟩::tail := t | none
    return (.write x n,tail)

def more : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (c,t) ← command ts
    return c::(← more n t)

def parse (ts : Tokens) : Option Program := do
  let p ← more 72 ts
  guard (p.any fun | .test .. => true | _ => false)
  return p

end JsProof.Test262.FunctionScriptLength
