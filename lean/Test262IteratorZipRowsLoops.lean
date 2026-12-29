import Test262IteratorZipRowsAssertions

/-!
Check each loop bound, update, body and message evaluation. The
descriptor helper inspects the complete key list before any destructive
probe and uses each expected key exactly once per loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipRows
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)


namespace Read
open IteratorZip.Read (same compare endCheck endObj decl initLog body push closePush nonLine
  natural bool staticMethod)
open KeyedTable.Read (Reader take label word text Atom)
open IteratorStream.Read (list commaList)

def nullPrototype (s : String) (t : Tokens) : Option Tokens := do
  endCheck (← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word s,.rp,.comma,.word "null"]
    (← same t))

def loopStart (s : String) (t : Tokens) : Option Tokens :=
  take [.word "for",.lp,.word "var",.word s,.eq,.decimal 0,.semi,.word s,.word "<",
    .word "iterables"] t

def loopBound (s : String) := take [.dot,.word "length",.semi,.word "++",.word s,.rp,.lc]

def result := take [.word "var",.word "results",.eq,.word "it",.dot,.word "next",.lp,.rp,.dot,
  .word "value",.semi]

def matrix (src : Input) (t : Tokens) : Option Program := do
  let .positional (.array first :: _) true := src | none
  let t ← loopBound "i" (← take [.lb,.decimal 0,.rb] (← loopStart "i" t))
  let t ← nullPrototype "results" (← result t)
  let t ← endCheck (← take [.word "Reflect",.dot,.word "ownKeys",.lp,.word "results",.rp,.dot,
    .word "length",.comma,.word "iterables",.dot,.word "length"] (← same t))
  let t ← loopBound "j" (← loopStart "j" t)
  let t ← endCheck (← take [.word "results",.lb,.word "j",.rb,.comma,.word "iterables",.lb,
    .word "j",.rb,.lb,.word "i",.rb] (← same t))
  let [] ← exhausted (← take [.rc,.rc] t) | none
  return ⟨src,.next first.length true,[.matrix]⟩

def getKeys (s : String) := take [.word "var",.word (s ++ "Keys"),.eq,.word "Reflect",.dot,
  .word "ownKeys",.lp,.word s,.rp,.semi]

def forKey := take [.word "for",.lp,.word "var",.word "key",.word "of",
  .word "expectedKeys",.rp,.lc]

def keyWalk (t : Tokens) : Option Tokens := do
  let t ← take [.word "actual",.lb,.word "key",.rb,.comma,.word "expected",.lb,.word "key",
    .rb,.comma] (← same (← forKey t))
  let (_,t) ← text t
  let t ← take [.plus,.word "String",.lp,.word "key",.rp,.rp,.semi,.rc] t
  let t ← take [.word "verifyProperty",.lp,.word "actual",.comma,.word "key",.comma,.lc] (← forKey t)
  let t ← take [.word "writable",.colon,.word "true",.comma,
    .word "enumerable",.colon,.word "true",.comma,
    .word "configurable",.colon,.word "true"] t
  take [.rp,.semi,.rc] (← endObj t)

def plainHeader (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "assertPlainObject",.lp,.word "actual",.comma,
    .word "expected",.rp,.lc] t
  let t ← nullPrototype "actual" t
  let t ← endCheck (← take [.word "assert",.lp,.word "Object",.dot,.word "isExtensible",.lp,
    .word "actual",.rp] t)
  let t ← getKeys "expected" (← getKeys "actual" t)
  let t ← endCheck (← take [.word "actualKeys",.comma,.word "expectedKeys"] (← compare t))
  take [.rc] (← keyWalk t)

def expected : Reader (Key × V) := fun t => do
  let (k,t) ← name t
  let (v,t) ← literal (← take [.colon] t)
  return ((k,v),t)

def plain (src : Input) (t : Tokens) : Option Program := do
  let t ← take [.word "assertPlainObject",.lp,.word "results",.comma,.lc] (← result t)
  let (pairs,t) ← commaList expected .rc 10 t
  let [] ← exhausted (← take [.rp,.semi] t) | none
  return ⟨src,.next 1 true,[.plain pairs]⟩

end Read
end JsProof.Test262.IteratorZipRows
