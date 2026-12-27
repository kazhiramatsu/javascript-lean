import Test262PromiseTailSyntax

/-!
The getter returns the native Promise value with no line break. The cleanup callback is an expression-bodied arrow and may settle independently. Only a fresh unshadowed output binding may be observed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseTail.Read
open PromiseMethod (take message sameLine variableId)

def settled : Reader Bool
  | ⟨.word "resolve",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: rest => some (false,rest)
  | ⟨.word "reject",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: rest => some (true,rest)
  | _ => none

def bool : Reader Bool
  | ⟨.word "true",_⟩ :: rest => some (true,rest)
  | ⟨.word "false",_⟩ :: rest => some (false,rest)
  | _ => none

def constructor : Reader Bool
  | ⟨.word "Promise",_⟩ :: rest => some (false,rest)
  | ⟨.word "FooPromise",_⟩ :: rest => some (true,rest)
  | _ => none

def instanceCheck (output : String) (ts : Tokens) : Option (InstanceCheck × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word output,.word "instanceof"] ts
  let (derived,t) ← constructor t
  let (v,t) ← bool (← take [.comma] t)
  return (⟨derived,v⟩,← message t)

def instances (output : String) : Nat → Tokens → Option (List InstanceCheck)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (check,tail) ← instanceCheck output ts
    return check :: (← instances output n tail)

def cleanup (ts : Tokens) : Option File := do
  let t ← take [.word "class",.word "FooPromise",.word "extends",.word "Promise",.lc,
    .word "static",.word "get",.lb,.word "Symbol",.dot,.word "species",.rb,
    .lp,.rp,.lc,.word "return"] ts
  guard (sameLine t)
  let t ← take [.word "Promise",.semi,.rc,.rc,.word "var"] t
  let (output,t) ← variableId t
  let (seed,t) ← settled (← take [.eq,.word "Promise",.dot] t)
  let t ← take [.dot,.word "finally",.lp,.lp,.rp] t
  guard (sameLine t)
  let (other,t) ← settled (← take [.arrow,.word "FooPromise",.dot] t)
  let claims ← instances output 12 (← take [.rp,.semi] t)
  guard (!claims.isEmpty)
  return .cleanup seed other claims

end JsProof.Test262.PromiseTail.Read
