import Test262IteratorZipGateSample
import Test262IteratorZipRead

/-!
Literal argument lists, property probes and primitive iterables. A
successful parse consumes the full token stream. Each use of a method
in a given script must be the same static method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := IteratorZip.Tokens
def lexAll := IteratorZip.lexAll

namespace Read
open KeyedTable.Read (Reader take datum label word Atom)
open IteratorStream.Read (list)
open IteratorZip.Read (same endCheck func decl thrown body nonLine endObj)
open GeneratorMeta (ascii)

def operand (keyed : Bool) : List KeyedTable.Read.Atom := if keyed then [.lc,.rc] else [.lb,.rb]
def target (keyed : Bool) := take [.word "Iterator",.dot,.word (IteratorZip.method keyed).key]
def endLoop := take [.rc]

def call (keyed : Bool) (args : List KeyedTable.Read.Atom) (t : Tokens) := do
  let t ← take [.lp] (← target keyed t)
  take [.rp,.semi] (← take args t)

def throwing (t : Tokens) := do
  func (← take [.word "TypeError",.comma] (← thrown t))

def caught (keyed : Bool) (args : List KeyedTable.Read.Atom) (t : Tokens) := do
  endCheck (← take [.rc] (← call keyed args (← throwing t)))

def loop (x xs : String) := take [.word "for",.lp,.word "var",.word x,
  .word "of",.word xs,.rp,.lc]

def simple : Reader Sample := fun t => do
  if let some u := take [.word "Symbol",.lp,.rp] t then return (.symbol,u)
  if let some u := take [.lc,.rc] t then return (.plain,u)
  if let some u := take [.lb,.rb] t then return (.emptyArray,u)
  if let some u := take [.word "Object",.lp] t then
    let (s,u) ← KeyedTable.Read.text u
    return (.boxed s,← take [.rp] u)
  let (d,t) ← datum t
  return (.primitive d,t)

def group (name : String) (reader : Reader Sample := simple) : Reader (List Sample) := fun t => do
  let (vs,t) ← list reader (← decl name t)
  guard (!vs.isEmpty)
  return (vs,← take [.semi] t)

def thrownBody (t : Tokens) := do
  let t ← nonLine (← take [.word "throw"] t)
  take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc] t

def getter (name : String) (t : Tokens) := do
  thrownBody (← body name (← take [.word "get"] t))

def primitiveInput (keyed : Bool) (t : Tokens) : Option (List Trial) := do
  let (vs,t) ← group "invalidIterables" simple t
  let t ← caught keyed [] t
  let t ← loop "iterables" "invalidIterables" t
  let t ← endLoop (← caught keyed [.word "iterables"] t)
  let t ← getter "mode" (← take [.lc] (← decl "badOptions" t))
  let t ← getter "padding" (← take [.comma] t)
  let t ← take [.semi] (← endObj t)
  let t ← loop "iterables" "invalidIterables" t
  let [] ← endLoop (← caught keyed [.word "iterables",.comma,.word "badOptions"] t) | none
  return [.invoke .missing .absent .typeError] ++
    vs.map (fun v => Trial.invoke v .absent .typeError) ++
    vs.map (fun v => Trial.invoke v (.object .raises .raises) .typeError)

def bare : Reader Sample := fun t => do
  let t ← take [.word "Object",.dot,.word "create",.lp,.word "null"] t
  if let some t := take [.rp] t then return (.bare false,t)
  let t ← func (← take [.comma,.lc,.word "next",.colon,.lc,.word "value",.colon] t)
  let t ← take [.rc,.rc,.comma,.word "return",.colon,.lc,.word "value",.colon] t
  let t ← endObj (← take [.rc,.rc] (← func t))
  return (.bare true,← take [.rp] t)

def missingIterator (keyed : Bool) (t : Tokens) : Option (List Trial) := do
  guard (!keyed)
  let (vs,t) ← group "invalidIterables" bare t
  let t ← loop "iterables" "invalidIterables" t
  let [] ← endLoop (← caught keyed [.word "iterables"] t) | none
  return vs.map (fun v => .invoke v .absent .typeError)

def metadata (keyed : Bool) (t : Tokens) : Option (List Trial) := do
  if let some u := same t then
    if let some u := take [.word "typeof"] u then
      let (s,u) ← KeyedTable.Read.text (← take [.comma] (← target keyed u))
      let [] ← endCheck u | none
      return [.typeof s]
    let t ← target keyed (← take [.word "Object",.dot,.word "getPrototypeOf",.lp] u)
    let [] ← endCheck (← take [.rp,.comma,.word "Function",.dot,.word "prototype"] t) | none
    return [.proto]
  let t ← take [.word "TypeError",.comma,.lp,.rp,.arrow,.lc,.word "new"] (← thrown t)
  let [] ← endCheck (← take [.rc] (← call keyed (operand keyed) t)) | none
  return [.construct]

def resultHelper (keyed : Bool) (t : Tokens) : Option (List Trial) := do
  let t ← call keyed (operand keyed) (← decl "iter" t)
  let t ← endCheck (← take [.word "assert",.lp,.word "iter",.word "instanceof",.word "Iterator"] t)
  let t ← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "iter",.rp,.comma] (← same t)
  let [] ← endCheck (← take [.word "getWellKnownIntrinsicObject",.lp,
    .str (ascii "%IteratorHelperPrototype%"),.rp] t) | none
  return [.invoke (.empty keyed) .absent .helper]

end Read
end JsProof.Test262.IteratorZipGate
