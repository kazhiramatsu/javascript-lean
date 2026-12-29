import Test262GeneratorArityParams
import Test262GeneratorArityObserve

/-!
Whole Script grammar. Declarations form a prefix and are installed
before observations. A reference must name a declaration in this
prefix. Every body is empty. No decorator, method call, class binding,
spread argument, object prototype or computed key is implicit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorArity
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open FunctionMetadata (FunctionValue State Request Path Member Label Command Transition ascii number)
open Defaults (Formal)

namespace Read
open KeyedTable.Read (Reader take word datum text label)

def declare : Reader Binding := fun t => do
  let (x,t) ← name (← take [.word "function"] t)
  let (ps,t) ← formals t
  return (⟨x,⟨.function,false,some x,ps⟩⟩,← take [.lc,.rc] t)

def declarations : Nat → Reader (List Binding)
  | 0,_ => none
  | n+1,t => do
    if let some (b,t) := declare t then
      let (rest,t) ← declarations n t
      return (b::rest,t)
    return ([],t)

def signature (ps : Formals) : Signature := ⟨.function,false,none,ps⟩

def classMember : Reader Subject := fun t => do
  if let some t := take [.word "constructor"] t then
    let (ps,t) ← formals t
    return (⟨.classConstructor,signature ps⟩,← take [.lc,.rc,.rc] t)
  let staticPart := take [.word "static"] t
  let (ps,t) ← formals (← take [.word "m"] (staticPart.getD t))
  let t ← take [.lc,.rc,.rc] t
  let t ← if staticPart.isSome then some t else take [.dot,.word "prototype"] t
  return (⟨.classMethod staticPart.isSome,signature ps⟩,← take [.dot,.word "m"] t)

def method : Reader Subject := fun t => do
  let (a,t) ← asyncPrefix t
  let (k,t) ← starred t
  let (ps,t) ← formals (← take [.word "m"] t)
  return (⟨.objectMethod,⟨k,a,none,ps⟩⟩,← take [.lc,.rc,.rc,.dot,.word "m"] t)

def subject (scope : List Binding) : Reader Subject := fun t => do
  if let some t := take [.lp] t then
    let (sig,t) ← lambda t
    return (⟨.expression,sig⟩,← take [.rp] t)
  if let some t := take [.lc] t then return ← method t
  if let some t := take [.word "class",.lc] t then return ← classMember t
  let (x,t) ← name t
  let b ← scope.find? fun b => b.name == x
  return (⟨.reference x,b.sig⟩,t)

def flagValue (key : String) : Reader Bool := fun t => do
  let (.flag b,t) ← datum (← take [.comma,.word key,.colon] t) | none
  return (b,t)

def property : Reader Observation := fun t => do
  let (sig,t) ← lambda t
  let (k,t) ← text (← take [.comma] t)
  guard (decide (k = ascii "name"))
  let (value,t) ← text (← take [.comma,.lc,.word "value",.colon] t)
  let (w,t) ← flagValue "writable" t
  let (e,t) ← flagValue "enumerable" t
  let (c,t) ← flagValue "configurable" t
  return (.name sig ⟨k,some (.text value),w,e,c⟩,← take [.rc,.rp,.semi] t)

def check (scope : List Binding) : Reader Observation := fun t => do
  if let some t := take [.word "verifyProperty",.lp] t then return ← property t
  let (q,t) ← subject scope (← take [.word "assert",.dot,.word "sameValue",.lp] t)
  let (n,t) ← nat (← take [.dot,.word "length",.comma] t)
  return (.length q n,← take [.semi] (← label t))

def observations (scope : List Binding) : Nat → Tokens → Option (List Observation)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (c,t) ← check scope t
    return c::(← observations scope n t)
end Read

def parse (t : Tokens) : Option Program := do
  let (bindings,t) ← Read.declarations 33 t
  return ⟨bindings,← Read.observations bindings 32 t⟩
end JsProof.Test262.GeneratorArity
