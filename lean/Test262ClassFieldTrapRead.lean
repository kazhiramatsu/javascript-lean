import Test262ClassFieldTrapSyntax

/-!
A logging handler records the actual values of its arguments. A
subsequent verification reads the public fields through proxy [[Get]]
and compares the log against independent source operands.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldTrap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open Objects.ClassDefinition (Pending Start fillVia FilledVia)
open JsProof.Test262.Runtime (Lexeme)
open CompoundAccess (plain)

namespace Read
open ProtoRealm.Read (take Reader)
open ProxyOrigin.Read (sameLine)
open ClassSchedule.Read (wordOf boolean)

def action (t : Tokens) : Option (Action × Tokens) := do
  let t ← take [.word "arr",.dot,.word "push",.lp] t
  if let some t := take [.word "key",.rp,.semi] t then return (.key,t)
  if let some t := take [.word "target",.rp,.semi] t then return (.target,t)
  return (.value,← take [.word "descriptor",.dot,.word "value",.rp,.semi] t)

def attr (name : String) (t : Tokens) : Option (Bool × Tokens) := do
  let (b,t) ← boolean (← take [.word "assert",.dot,.word "sameValue",.lp,.word "descriptor",
    .dot,.word name,.comma] t)
  return (b,← take [.rp,.semi] t)

def logBody (t : Tokens) : Option (Log × Tokens) := do
  let (a,t) ← action t
  let (b,t) ← action t
  let (c,t) ← action t
  let (e,t) ← attr "enumerable" t
  let (config,t) ← attr "configurable" t
  let (w,t) ← attr "writable" t
  let t ← take [.word "return"] t
  sameLine t
  let t ← take [.word "Reflect",.dot,.word "defineProperty",.lp,.word "target",.comma,
    .word "key",.comma,.word "descriptor",.rp,.semi] t
  return (⟨[a,b,c],e,config,w⟩,t)

def get (t : Tokens) : Option (Access × Tokens) := do
  let (name,t) ← wordOf ["f","g"]
    (← take [.word "assert",.dot,.word "sameValue",.lp,.word "t",.dot] t)
  let (d,t) ← datum (← take [.comma] t)
  return (⟨name,d⟩,← take [.rp,.semi] t)

def expected (t : Tokens) : Option (Expected × Tokens) := do
  if let some t := take [.word "expectedTarget"] t then return (.target,t)
  let (d,t) ← datum t
  return (.literal d,t)

def entries : Nat → Reader (List Expected)
  | 0,_ => none
  | n+1,t => do
    let (item,t) ← expected t
    if let some t := take [.rb] t then return ([item],t)
    let (xs,t) ← entries n (← take [.comma] t)
    return (item::xs,t)

def log (t : Tokens) : Option Program := do
  let t ← take [.word "let",.word "arr",.eq,.lb,.rb,.semi,.word "let",.word "expectedTarget",
    .eq,.word "null",.semi] t
  let (body,t) ← logBody (← handler true t)
  let (fields,t) ← derived "Test" t
  let t ← take [.word "let",.word "t",.eq,.word "new",.word "Test",.lp,.rp,.semi] t
  let (a,t) ← get t
  let (b,t) ← get t
  let (vs,t) ← entries 24
    (← take [.word "assert",.dot,.word "compareArray",.lp,.word "arr",.comma,.lb] t)
  let [] ← take [.rp,.semi] t | none
  return .log body fields [a,b] vs
end Read

def parse (t : Tokens) := Read.trap t <|> Read.frozen t <|> Read.log t
end JsProof.Test262.ClassFieldTrap
