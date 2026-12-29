import Test262IteratorDraftRealm

/-!
Pinned propertyHelper descriptors support both attribute orderings.
A field naming the method object must use the original owner and
identity. The constructor probe uses the inherited join method of a
newly created array iterator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorDraft
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii fn hidden Probe)

abbrev Tokens := GeneratorMeta.Tokens
def lexAll := GeneratorMeta.lexAll

inductive Program where
  | metadata (method : Method) (field : Option Text) (q : Probe)
  | construct
  deriving Repr, Lean.ToExpr

namespace Read
open GeneratorMeta.Read (take boolean datum label)

def attrs (expected : Option Datum) (t : Tokens) : Option Probe := do
  let (w,e,t) ← if let some rest := take [.word "writable",.colon] t then do
    let (w,t) ← boolean rest
    let (e,t) ← boolean (← take [.comma,.word "enumerable",.colon] t)
    some (w,e,t)
  else do
    let (e,t) ← boolean (← take [.word "enumerable",.colon] t)
    let (w,t) ← boolean (← take [.comma,.word "writable",.colon] t)
    some (w,e,t)
  let (c,t) ← boolean (← take [.comma,.word "configurable",.colon] t)
  let [] ← take [.rc,.rp,.semi] ((take [.comma] t).getD t) | none
  return .descriptor expected w e c

def target (m : Method) :=
  if m = .join then take [.word "Iterator",.dot,.word "prototype"]
  else take [.word "Iterator"]

def site (m : Method) (t : Tokens) := do take [.dot,.word m.key] (← target m t)

def method (m : Method) (t : Tokens) : Option Program := do
  let t ← target m t
  if let some t := take [.comma,.str (ascii m.key),.comma,.lc] t then
    let t ← if m = .join then some t else do
      let t ← site m (← take [.word "value",.colon] t)
      take [.comma] t
    return .metadata m none (← attrs none t)
  let (.text field,t) ← datum (← take [.dot,.word m.key,.comma] t) | none
  guard (decide (field = ascii "length" ∨ field = ascii "name"))
  let (d,t) ← datum (← take [.comma,.lc,.word "value",.colon] t)
  return .metadata m (some field) (← attrs (some d) (← take [.comma] t))

def probe (t : Tokens) : Option Program := do
  let t ← take [.word "assert",.lp,.bang,.word "isConstructor",.lp] t
  let t ← label (← take [.rp] (← site .join t))
  let t ← take [.semi,.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc,.word "var",.word "iterator",.eq] t
  let t ← take [.lb,.rb,.dot,.word "values",.lp,.rp,.semi,.word "new",.word "iterator"] t
  let [] ← take [.dot,.word "join",.lp,.rp,.semi,.rc,.rp,.semi] t | none
  return .construct
end Read

def parse (tokens : Tokens) : Option Program := do
  if let some t := GeneratorMeta.Read.take [.word "verifyProperty",.lp] tokens then
    Read.method .join t <|> Read.method .zip t <|> Read.method .zipKeyed t
  else Read.probe tokens
end JsProof.Test262.IteratorDraft
