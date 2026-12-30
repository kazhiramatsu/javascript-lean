import Test262DateJSONSequenceScan

/-! Property lists reject duplicate keys during evaluation. Only fixed function bodies and non-computed keys are read. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateJSONSequence
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V str flag num ascii)
open Dates.CallNow (Reading)
open JsProof.Test262.Runtime (Tokens Lexeme)

def member : Reader (Field × Init)
  | ⟨.word "get",_⟩::ts => do
    let (f,t) ← field ts
    let (c,u) ← body (← take [.lp,.rp,.lc] t)
    return ((f,.getter c),← take [.semi,.rc] u)
  | ts => do
    let (f,t) ← field ts
    let t ← take [.colon] t
    if let some (x,rest) := atom t then return ((f,.literal x),rest)
    let (b,r,rest) ← readFn t
    return ((f,.ordinary b r),rest)

def members : Nat → Reader Members
  | 0,_ => none
  | n+1,ts => do
    let (p,t) ← member ts
    match t with
    | ⟨.comma,_⟩::u =>
      let (more,tail) ← members n u
      return (p::more,tail)
    | ⟨.rc,_⟩::u => return ([p],u)
    | _ => none

def target : Reader Receiver
  | ⟨.word "null",_⟩::t => some (.null,t)
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.lc,_⟩::⟨.rc,_⟩::t => some (.literal [],t)
  | ⟨.lc,_⟩::t => do
    let (xs,rest) ← members 3 t
    return (.literal xs,rest)
  | _ => none

def startCall := [Lexeme.word "dateToJSON",.dot,.word "call",.lp]

def inner (ts : Tokens) : Option (Receiver × Tokens) := do
  let (obj,t) ← target (← take startCall ts)
  return (obj,← take [.rp] t)

def ending : Tokens → Option Tokens
  | ⟨.comma,_⟩::⟨.str _,_⟩::t => take endAssert t
  | t => take endAssert t

def comparison (ts : Tokens) : Option (Statement × Tokens) := do
  let t ← take sameValue ts
  if let some u := take [.word "called",.comma] t then
    let (b,k) ← boolean u
    return (.checkCalled b,← ending k)
  if let some u := take [.word "asserted",.comma] t then
    let (b,k) ← boolean u
    return (.checkAsserted b,← ending k)
  let (r,u) ← inner t
  let (x,rest) ← atom (← take [.comma] u)
  return (.borrowed r (.primitive x),← ending rest)

def storeR := [Lexeme.word "var",.word "r",.eq]

def typeErrorCheck (ts : Tokens) : Option (Statement × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc] ts
  let (r,u) ← inner ((take storeR t).getD t)
  return (.borrowed r .typeError,← ending (← take [.semi,.rc] u))

end JsProof.Test262.DateJSONSequence
