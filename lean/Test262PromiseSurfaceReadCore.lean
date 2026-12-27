import Test262PromiseSurfaceSyntax

/-!
Predeclare only p, instance, desc or descriptor, with fixed right-hand sides.
The arrow in the empty executor has a restricted production. Compare index
operations as whole expressions, including the nonnegative guard.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSurface.Read
open JsProof.Test262.Runtime (Lexeme)
open GeneratorMeta (ascii)
open PromiseMethod (take sameLine message)

inductive Scope where
  | global
  | descriptor (name : String)
  | instance
  | record
  deriving Repr, DecidableEq

def prelude (ts : Tokens) : Option (Scope × Setup × Tokens) := do
  if let some t := take [.word "var",.word "p",.eq] ts then
    if let some tail := take [.word "new",.word "Promise",.lp,.word "function",.lp,.rp,.lc,.rc,.rp,.semi] t then
      return (.instance,.pending,tail)
    let ⟨.number n,_⟩ :: more ← take [.word "Promise",.dot,.word "resolve",.lp] t | none
    return (.instance,.ready n,← take [.rp,.semi] more)
  if let some t := take [.word "var",.word "instance",.eq,.word "Promise",.dot,.word "withResolvers",.lp,.rp,.semi] ts then
    return (.record,.bundle,t)
  if let ⟨.word "var",_⟩ :: ⟨.word x,_⟩ :: t := ts then
    guard (x == "desc" || x == "descriptor")
    let t ← take [.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,
      .word "Promise",.comma,.word "Symbol",.dot,.word "species",.rp,.semi] t
    return (.descriptor x,.bare,t)
  return (.global,.bare,ts)

def method : Reader Method
  | ⟨.word "catch",_⟩ :: rest => some (.recover,rest)
  | ⟨.word "finally",_⟩ :: rest => some (.cleanup,rest)
  | ⟨.word "then",_⟩ :: rest => some (.chain,rest)
  | _ => none

def bool : Reader Bool
  | ⟨.word "true",_⟩ :: t => some (true,t)
  | ⟨.word "false",_⟩ :: t => some (false,t)
  | _ => none

def construct (ts : Tokens) : Option File := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "isConstructor",
     .lp,.word "Promise",.rp,.comma] ts
  let (expected,t) ← bool t
  let t ← take [.word "new",.word "Promise",.lp,.lp,.rp] (← message t)
  guard (sameLine t)
  let [] ← take [.arrow,.lc,.rc,.rp,.semi] t | none
  return {setup := .create expected}

def order (ts : Tokens) : Option File := do
  let t ← take [.word "var",.word "propNames",.eq,.word "Object",.dot,
    .word "getOwnPropertyNames",.lp,.word "Promise",.rp,.semi] ts
  let t ← take [.word "var",.word "lengthIndex",.eq,.word "propNames",.dot,
    .word "indexOf",.lp,.str (ascii "length"),.rp,.semi] t
  let t ← take [.word "var",.word "nameIndex",.eq,.word "propNames",.dot,
    .word "indexOf",.lp,.str (ascii "name"),.rp,.semi] t
  let t ← take [.word "assert",.lp,.word "lengthIndex",ProxyCreate.ge,.number 0,.both,
    .word "nameIndex",.same,.word "lengthIndex",.plus,.number 1] t
  let [] ← message t | none
  return {checks := [.order]}

end JsProof.Test262.PromiseSurface.Read
