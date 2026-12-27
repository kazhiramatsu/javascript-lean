import Test262AsyncGeneratorBrandSyntax

/-!
The implicit semicolon after syncGenerator() is permitted only at a line break before the next var declaration. An explicit throw cannot be split. Both handlers and the negated instanceof check have fixed control flow. The diagnostic string payload never selects the expected constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorBrand.Read
open Destructuring.Read (take)

def sameLine : Tokens → Option Tokens
  | ts@(⟨_,false⟩ :: _) => some ts
  | _ => none

def endLine : Tokens → Option Tokens
  | ⟨.semi,_⟩ :: t => some t
  | ts@(⟨_,true⟩ :: _) => some ts
  | _ => none

def setup (ts : Tokens) : Option (Setup × Tokens) := do
  let t ← take [.word "async"] ts
  let t ← take [.word "function",.star,.word "g",.lp,.rp,.lc,.rc,
    .word "var",.word "AsyncGeneratorPrototype",.eq,.word "Object",.dot,
    .word "getPrototypeOf",.lp,.word "g",.rp,.dot,.word "prototype",.semi] (← sameLine t)
  if let some tail := take [.word "var",.word "symbol",.eq,.word "Symbol",.lp,.rp,.semi] t then
    return (.symbol,tail)
  let t ← take [.word "function",.star,.word "syncGenerator",.lp,.rp,.lc,.rc,
    .word "var",.word "syncIterator",.eq,.word "syncGenerator",.lp,.rp] t
  return (.sync,← endLine t)

def method : Reader Method
  | ⟨.word "next",_⟩ :: t => some (.next,t)
  | ⟨.word "return",_⟩ :: t => some (.close,t)
  | ⟨.word "throw",_⟩ :: t => some (.raise,t)
  | _ => none

def receiver : Reader Receiver
  | ⟨.word "symbol",_⟩ :: t => some (.symbol,t)
  | ⟨.word "syncIterator",_⟩ :: t => some (.syncIterator,t)
  | ⟨.word "g",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "prototype",_⟩ :: t => some (.prototype,t)
  | ⟨.word "g",_⟩ :: t => some (.factory,t)
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: t => some (.plain,t)
  | ⟨.word "function",_⟩ :: t => do return (.function,← take [.lp,.rp,.lc,.rc] t)
  | ts => do
    let (x,t) ← AsyncGen.scalar ts
    return (.scalar x,t)

def target : Reader Target
  | ⟨.word "TypeError",_⟩ :: t => some (.type,t)
  | ⟨.word "Error",_⟩ :: t => some (.error,t)
  | ⟨.word "RangeError",_⟩ :: t => some (.range,t)
  | _ => none

def failure (appendReason : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "throw"] ts
  let ⟨.str _,_⟩ :: t ← take [.word "new",.word "Test262Error",.lp] (← sameLine t) | none
  let t ← take [.plus] t
  let t ← if appendReason then take [.word "e"] t else
    match t with | ⟨.str _,_⟩ :: t => some t | _ => none
  take [.rp,.semi] t

def call (scope : Setup) (ts : Tokens) : Option (Call × Tokens) := do
  let (fn,t) ← method (← take [.word "AsyncGeneratorPrototype",.dot] ts)
  let (arg,t) ← receiver (← take [.dot,.word "call",.lp] t)
  guard (arg.bound scope)
  let t ← take [.rp,.dot,.word "then",.lp,.word "function",.lp,.rp,.lc] t
  let t ← take [.rc,.comma,.word "function",.lp,.word "e",.rp,.lc,
    .word "if",.lp,.bang,.lp,.word "e",.word "instanceof"] (← failure false t)
  let (ctor,t) ← target t
  let t ← take [.rp,.rp,.lc] t
  let t ← take [.rc,.rc] (← failure true t)
  let t := match t with | ⟨.comma,_⟩ :: t => t | _ => t
  return (⟨fn,arg,ctor⟩,← take [.rp] t)

end JsProof.Test262.AsyncGeneratorBrand.Read
