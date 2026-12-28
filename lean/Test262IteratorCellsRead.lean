import Test262IteratorCellsSyntax

/-!
A literal source is separate from its expected array. Recover an
object deletion, the destination constructor and the exact loop bound.
For compareArray read both expected arrays and the arrow body.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCells
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (small equal expected instanceOf)
open IteratorCopy.Read (endObject)
open IteratorMap.Read (copy aliasName)

namespace Read

def loop (owner expectedName : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp,.word "var",.word "j",.eq,.decimal 0,.semi,.word "j",
    .word "<",.word owner,.dot,.word "length",.semi,.word "j",.word "++",.rp,.lc] t
  take [.rc] (← equal [.word "a",.lb,.word "j",.rb]
    [.word expectedName,.lb,.word "j",.rb] t)

def copied (ts : Tokens) : Option Program := do
  let (original,t) ← declaration "array" ts
  if let some (xs,t) := declaration "expectedArray" t then
    let ((n,fields),t) ← object t
    let (k,t) ← small (← take [.word "delete",.word "obj",.lb] t)
    let t ← take ([.rb,.semi] ++ binding "a" ++ copy ++ [.word "obj",.rp,.semi]) t
    let [] ← loop "expectedArray" "expectedArray" t | none
    return .delete original xs n fields k
  let ((n,fields),t) ← object t
  let t ← take (binding "a" ++ IteratorBuild.Read.fromCall "Object" ++ [.word "obj",.rp,.semi]) t
  let (.text kind,t) ← expected [.word "typeof",.word "a"] t | none
  let [] ← loop "a" "array" t | none
  return .boxed original n fields kind

def failed (t : Tokens) : Option Program := do
  let (xs,t) ← declaration "array" t
  let t ← take ([.word "function",.word "mapFnThrows",.lp,.word "value",.comma,
    .word "index",.comma,.word "obj",.rp,.lc] ++ IteratorCopy.Read.thrown ++ [.rc]) t
  let (.testError,t) ← IteratorCopy.Read.assertion t | none
  let [] ← IteratorCopy.Read.closeCall (← take [.lp,.word "array",.comma,.word "mapFnThrows"] t)
    | none
  return .failed xs

def create (name : String) : Atoms :=
  [.word "const",.word name,.eq] ++ copy ++ [.lc,.word "length",.rc,.rp]

def compare (name : String) : Reader Elements := fun t => do
  let t ← equal [.word name,.dot,.word "length"] [.word "length"] (← take [.semi] t)
  let (xs,t) ← array (← take [.word "assert",.dot,.word "compareArray",.lp,.word name,.comma] t)
  return (xs,← endAssertion t)

def missing (ts : Tokens) : Option Program := do
  let (n,t) ← small (← take [.word "const",.word "length",.eq] ts)
  guard (decide (n ≤ 8))
  let (left,t) ← compare "newlyCreatedArray" (← take ([.semi] ++ create "newlyCreatedArray") t)
  let (v,t) ← value (← take (create "newlyCreatedAndMappedArray" ++
    [.dot,.word "map",.lp,.word "x",.arrow]) t)
  let (right,[]) ← compare "newlyCreatedAndMappedArray" (← take [.rp] t) | none
  return .missing n left v right

end Read

def parse (t : Tokens) : Option Program :=
  Read.direct t <|> Read.copied t <|> Read.failed t <|> Read.missing t
end JsProof.Test262.IteratorCells
