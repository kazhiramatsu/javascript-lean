import Test262TypedSortGateSyntax

/-!
The loop visits each element exactly once, in array order. The
message argument is explicit String(value), including for a Symbol.
The abrupt callback counts first and throws only at count 1.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Capacity)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout target callbackId firstId secondId)
open TypedArrayIndex (Sample Prepared)
open KeyedTable.Read (Reader take datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family raises create binding same finish nat)

def enterCopy (t : Tokens) : Option Tokens := do
  let t ← take [.word "testWithTypedArrayConstructors",.lp,.lp,.word "TA",
    .comma,.word "makeCtorArg",.rp,.arrow,.lc] t
  return t

def copied (t : Tokens) : Option Program := do
  let t ← take [.lb] (← take (binding "invalidComparators") t)
  let (cs,t) ← commaList 24 t
  let t ← enterCopy (← take [.semi] t)
  let (xs,t) ← create .numeric (← take [.word "const",.word "ta",.eq] t)
  let t ← take [.semi,.word "for",.lp,.word "var",.word "i",.eq,.decimal 0,.semi] t
  let t ← take [.word "i",.word "<",.word "invalidComparators",.dot,.word "length",.semi,.word "i"] t
  let t ← take [.rp,.lc] (← KeyedScan.postfixInc t)
  let t ← take [.word "ta",.dot,.word "toSorted",.lp] (← take (raises "TypeError") t)
  let t ← take [.word "invalidComparators",.lb,.word "i",.rb,.rp,.semi,.rc,.comma] t
  let t ← take [.word "String",.lp,.word "invalidComparators",.lb,.word "i",.rb,.rp] t
  let [] ← take [.rp,.semi,.rc,.rc,.rp,.semi] t | none
  return ⟨.numeric,xs,.bad true cs⟩

def caught (t : Tokens) : Option Program := do
  let t ← take [.decimal 0,.semi] (← take (binding "calls") (← enterCopy t))
  let (xs,t) ← create .numeric (← take (binding "ta") t)
  let t ← take [.semi,.word "try",.lc,.word "ta",.dot,.word "toSorted",.lp] t
  let t ← take [.lp,.rp,.arrow,.lc,.word "++",.word "calls",.semi] t
  let t ← take [.word "if",.lp,.word "calls"] t
  let ⟨.equal true false,_,_⟩::t := t | none
  let t ← take [.decimal 1,.rp,.lc,.word "throw",.word "new",.word "Test262Error"] t
  let t ← take [.lp,.rp,.semi,.rc,.rc,.rp,.semi,.rc] t
  let t ← take [.word "catch",.lp,.word "e",.rp,.lc,.rc] t
  let (n,t) ← nat (← take [.word "calls",.word "<="] (← take same t))
  let t ← finish (← take [.comma,.word "true"] t)
  let [] ← take [.rc,.rp,.semi] t | none
  return ⟨.numeric,xs,.stop n⟩

def inplace (t : Tokens) : Option Program := do
  let (f,t) ← family t
  let (xs,t) ← create f (← take (binding "sample") t)
  let (cs,t) ← assertions 24 (← take [.semi] t)
  let t ← take [.comma,.word "null",.comma,.word "null",.comma] t
  let [] ← take [.lb,.str (ascii "immutable"),.rb,.rp,.semi] t | none
  return ⟨f,xs,.bad false cs⟩

def parse (ts : Tokens) : Option Program := copied ts <|> caught ts <|> inplace ts
end JsProof.Test262.TypedSortGate
