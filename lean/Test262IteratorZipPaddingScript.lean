import Test262IteratorZipPaddingRead

/-!
Read keys.slice and split arguments, the actual mapping callback and
the proxy forwarding receiver. The result log is compared against the
source's own key list, independently of the padding keys.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipPadding
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open IteratorZipProxy (Memory initial dense literal proxy custom expect Opened opened)

namespace Read
open IteratorZip.Read (same compare endCheck endObj decl initLog body push closePush nonLine
  natural bool staticMethod checkThis)
open KeyedTable.Read (Reader take label word text Atom datum)
open IteratorStream.Read (list commaList)
open IteratorZipGate.Read (caught loop)
open IteratorZipProxy.Read (event answer returnsSelf next elementIterator factory
  proxyHead allow getEnd finish args)

def keys : Reader Text := fun t => do
  let t ← take [.word "function",.word "makeKeys",.lp,.word "k",.rp,.lc] t
  let (alphabet,t) ← text (← decl "str" t)
  let t ← endCheck (← take [.semi,.word "assert",.lp,.word "k",.word "<=",.word "str",.dot,
    .word "length"] t)
  let t ← take [.word "str",.dot,.word "slice",.lp,.decimal 0,.comma,.word "k",.rp,.dot,
    .word "split",.lp,.str [],.rp,.semi,.rc] (← answer t)
  return (alphabet,t)

def make (s : String) := take [.word "makeKeys",.lp,.word s,.rp]

def fromKeys (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "fromKeys",.lp,.word "keys",.comma,.word "value",.rp,.lc] t
  let t ← take [.word "Object",.dot,.word "fromEntries",.lp,.word "keys",.dot,.word "map",.lp,
    .word "function",.lp,.word "k",.rp,.lc] (← answer t)
  take [.lb,.word "k",.comma,.word "value",.rb,.semi,.rc,.rp,.rp,.semi,.rc] (← answer t)

def padding (t : Tokens) : Option Tokens := do
  let t ← proxyHead (← decl "padding" (← initLog t))
  let t ← make "k" (← take [.word "fromKeys",.lp] t)
  let t ← allow (← take [.comma,.word "undefined",.rp] t)
  let t ← push (← take [.lc] (← args "get" t))
  finish (← getEnd (← take [.word "propertyKey",.rp,.semi] t))

def named (t : Tokens) : Option Program := do
  let (s,t) ← keys t
  let (last,t) ← bound "n" (← fromKeys t)
  let t ← make "n" (← decl "keys" t)
  let t ← decl "iterables" (← take [.semi] t)
  let t ← take [.word "fromKeys",.lp,.word "keys",.comma,.lb,.rb,.rp,.semi] t
  let (extra,t) ← bound "k" t
  check "keys" (← zip true (← padding t))
  return ⟨last,extra,.record s⟩

end Read

def parse (t : Tokens) : Option Program := Read.arrays t <|> Read.named t
end JsProof.Test262.IteratorZipPadding
