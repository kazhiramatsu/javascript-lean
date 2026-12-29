import Test262TypedSortStableScan

/-!
Parse the callback, Array.from initializer, helper policy, every entry
of the expected array, and the two comparisons against actual return
values of sort. The expected list never supplies the sort order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text Reader Atom)
open Assignments (ascii)

structure Program where
  size : Nat
  expected : List Nat
  deriving Repr, Lean.ToExpr

namespace Read

def half (x : String) :=
  take [.lp,.word x,.word "/",.decimal 4,.word "|",.decimal 0,.rp]

def header : Reader Nat := fun t => do
  let t ← take [.word "const",.word "compare",.eq,.lp,.word "a",.comma,.word "b",.rp,.arrow] t
  let t ← half "b" (← take [.minus] (← half "a" t))
  let t ← take [.semi,.word "testWithTypedArrayConstructors",.lp,.lp,.word "TA",.comma,
    .word "makeCtorArg",.rp,.arrow,.lc] t
  let t ← take [.word "const",.word "array",.eq,.word "Array",.dot,.word "from",.lp,.lc,
    .word "length",.colon] t
  let ⟨.decimal n,_,_⟩::t := t | none
  return (n,← take [.rc,.comma,.lp,.word "_",.comma,.word "i",.rp,.arrow,.word "i",.rp,.semi] t)

def beginCall (x : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word x,.eq,.word "new",.word "TA",.lp,.word "makeCtorArg",
    .lp,.word "array",.rp,.rp,.semi] t
  let t ← take [.word "assert",.lp,.word "compareArray",.lp,.word x] t
  take [.dot,.word "sort",.lp,.word "compare",.rp,.comma] t

def close (msg : String) := take [.rp,.comma,.str (ascii msg),.rp,.semi]

def values : Nat → Reader (List Nat)
  | 0,_ => none
  | k+1,t => do
    if let some rest := take [.rb] t then return ([],rest)
    let ⟨.decimal n,_,_⟩::t := t | none
    if let some rest := take [.rb] t then return ([n],rest)
    let (ns,t) ← values k (← take [.comma] t)
    return (n::ns,t)

def start : Reader Nat := fun t => do
  let (n,t) ← header t
  let t ← close "pre-sorted" (← take [.word "array"] (← beginCall "typedArray1" t))
  let t ← take [.word "array",.dot,.word "reverse",.lp,.rp,.semi] t
  return (n,← take [.lb] (← beginCall "typedArray2" t))

def endCall (t : Tokens) : Option Unit := do
  let t ← close "not presorted" t
  let [] ← take [.rc,.comma,.word "null",.comma,.word "null",.comma,.lb,
    .str (ascii "immutable"),.rb,.rp,.semi] t | none
  return ()

end Read

def parse (t : Tokens) : Option Program := do
  let (n,t) ← Read.start t
  let (xs,t) ← Read.values 129 t
  Read.endCall t
  return ⟨n,xs⟩
end JsProof.Test262.TypedSortStable
