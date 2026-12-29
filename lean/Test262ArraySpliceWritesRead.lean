import Test262ArraySpliceWritesSyntax

/-!
The for-in condition requires the own-property check before
the strict key comparison. All conjunctions and both comparisons
after the write and deletion are mandatory.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySpliceWrites
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Id (source arrayProto arrayCtor root)
open ArrayThis.Read (eq3 returned bool)
open ArrayThis (checkedField checked_get)
open Assign (lengthKey indexKey)
open Assignments (ascii)

namespace Read

def values (t : Tokens) : Option ((Text × Text × Text × Text) × Tokens) := do
  let t ← take (initial "verifyValue") t
  let t ← eq3 (← take [.word "verifyValue",.eq,.word "arr",.dot,.word "length"] t)
  let t ← both (← take [.decimal 3] t)
  let (a,t) ← text (← eq3 (← take (slot "arr" 0) t))
  let (b,t) ← text (← eq3 (← take (slot "arr" 1) (← both t)))
  let (c,t) ← text (← eq3 (← take (slot "arr" 2) (← both t)))
  let (d,t) ← text (← eq3 (← take (slot "newArr" 0) (← both t)))
  let t ← eq3 (← take [.word "newArr",.dot,.word "length"] (← both t))
  return ((a,b,c,d),← take [.decimal 1,.semi] t)

def enumeration (t : Tokens) : Option Tokens := do
  let t ← take (initial "verifyEnumerable") t
  let t ← take [.word "for",.lp,.word "var",.word "p",.word "in",.word "newArr",.rp,.lc,
    .word "if",.lp] t
  let t ← eq3 (← take [.word "p"] (← both (← take own t)))
  take [.str (ascii "0"),.rp,.lc,.word "verifyEnumerable",.eq,.word "true",.semi,.rc,.rc] t

def write : Reader (Nat × Nat) := fun t => do
  let t ← take (slot "newArr" 0) (← take (initial "verifyWritable") t)
  let (update,t) ← nat (← take [.eq] t)
  let t ← take [.semi,.word "verifyWritable",.eq] t
  let (expected,t) ← nat (← eq3 (← take (slot "newArr" 0) t))
  return ((update,expected),← take [.semi] t)

def deletion (t : Tokens) : Option Tokens := do
  let t ← take [.word "delete"] (← take (initial "verifyConfigurable") t)
  let t ← take [.semi,.word "verifyConfigurable",.eq] (← take (slot "newArr" 0) t)
  take [.semi] (← take own t)

def ordinary (t : Tokens) : Option Ordinary := do
  let (a,t) ← text (← take [.word "var",.word "arr",.eq,.lb] t)
  let (b,t) ← text (← take [.comma] t)
  let (c,t) ← text (← take [.comma] t)
  let t ← take [.rb,.semi,.word "Array",.dot,.word "prototype",.lb,.decimal 0,.rb,.eq] t
  let (proto,t) ← text t
  let t ← take [.semi,.word "var",.word "newArr",.eq,.word "arr",.dot,.word "splice",.lp,
    .decimal 2,.comma,.decimal 1,.comma] t
  let (d,t) ← text t
  let ((x,y,z,w),t) ← values (← take [.rp,.semi] t)
  let ((u,v),t) ← write (← enumeration t)
  let (owned,[]) ← asserted (← deletion t) | none
  return ⟨a,b,c,proto,d,x,y,z,w,u,v,owned⟩

end Read

def parse : Tokens → Option Program
  | t@(⟨.word "var",_,_⟩::⟨.word "log",_,_⟩::_) => (Read.trapped t).map .trapped
  | t => (Read.ordinary t).map .ordinary
end JsProof.Test262.ArraySpliceWrites
