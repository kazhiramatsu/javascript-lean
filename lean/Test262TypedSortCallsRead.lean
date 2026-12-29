import Test262TypedSortCallsSyntax
import Test262IteratorStreamSyntax

/-!
Preserve the two argument slot numbers separately. The diagnostic
labels in the assertion messages do not determine those indices.
Restrict the array argument to an actual list, not a length overload.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column)
open TypedArrays.Order (Query Allowed)
open TypedArrays.Order.Abort (issue)
open KeyedTable.Read (take text Reader)
open TypedCallback.Read (family binding simple finish same raises nat)
open Assignments (ascii)
abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

namespace Read

def receiver (t : Tokens) : Option Tokens := do
  let t ← take (binding "expectedThis") t
  let t ← take [.lp,.word "function",.lp,.rp,.lc,.word "return"] t
  let ⟨.word "this",_,false⟩::t := t | none
  take [.semi,.rc,.rp,.lp,.rp,.semi] t

def run := take [.word "sample",.dot,.word "sort",.lp,.word "comparefn",.rp,.semi]

def fn (t : Tokens) : Option Tokens := do take simple (← take (binding "comparefn") t)

def stop : Reader Mode := fun t => do
  let t ← fn (← take [.decimal 0,.semi] t)
  let t ← take [.word "calls",.word "+=",.decimal 1,.semi,.word "throw"] t
  let ⟨.word "new",_,false⟩::t := t | none
  let t ← take [.word "Test262Error",.lp,.rp,.semi,.rc,.semi] t
  let t ← run (← take (raises "Test262Error") t)
  let t ← take same (← take [.rc,.rp,.semi] t)
  let (n,t) ← nat (← take [.word "calls",.comma] t)
  return (.stop n,← finish t)

def index (t : Tokens) := take [.word "args",.lb,.decimal 1,.rb] t

def item : Reader Test := fun t => do
  let t ← index (← take same t)
  let (k,t) ← nat (← take [.lb] t)
  let (d,t) ← KeyedTable.Read.datum (← take [.rb,.comma] t)
  return (⟨k,d⟩,← finish t)

def save : Reader Mode := fun t => do
  let t ← fn (← take [.lb,.rb,.semi] t)
  let t ← take [.word "calls",.dot,.word "push",.lp,.lb,.word "this",.comma,
    .word "arguments",.rb,.rp,.semi,.rc,.semi] t
  let t ← run t
  let t ← finish (← take [.word "assert",.lp,.word "calls",.dot,.word "length",.word ">",.decimal 0] t)
  let t ← take [.word "calls",.dot,.word "forEach",.lp,.word "function",.lp,.word "args",.rp,.lc] t
  let t ← finish (← take [.word "args",.lb,.decimal 0,.rb,.comma,.word "expectedThis"] (← take same t))
  let t ← finish (← take [.dot,.word "length",.comma,.decimal 2] (← index (← take same t)))
  let (x,t) ← item t
  let (y,t) ← item t
  return (.save x y,← take [.rc,.rp,.semi] t)

end Read

def parse (t : Tokens) : Option Program := do
  let direct := Read.receiver t
  let (f,t) ← family (direct.getD t)
  let t ← take [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp,.lb] (← take (binding "sample") t)
  let (xs,t) ← TypedCallback.Read.array f 11 t
  let t ← take (binding "calls") (← take [.rp,.rp,.semi] t)
  let (how,t) ← if direct.isSome then Read.save t else Read.stop t
  let [] ← take [.rc,.comma,.word "null",.comma,.word "null",.comma,.lb,
    .str (ascii "immutable"),.rb,.rp,.semi] t | none
  return ⟨f,xs,how⟩
end JsProof.Test262.TypedSortCalls
