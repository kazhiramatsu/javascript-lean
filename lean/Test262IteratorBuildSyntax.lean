import Test262IteratorCopyRead
import ObjectArrayFromWrites
import ObjectArrayFromLaws
import ObjectIteratorIndexedData
import ObjectIteratorSeries
import ObjectCallbackFrames
import Test262CopyHelper

/-!
Array.from construction with both source protocols, an explicit
nonconstructor, the built-in Object and ordinary JS constructors.
An observed length or descriptor value is an independent operand.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuild
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCopy.Read (endAssertion)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorCopy.lexAll

inductive Program where
  | forward (length : Nat) (arity first : Datum)
  | custom (start delta : Number) (count arity : Datum)
  | emptyObject
  | fallback (length : Datum)
  | replace (generator : Bool) (seed next expected : Nat)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .replace .. => true
  | _ => false

namespace Read

def fromCall (ctor : String) : List KeyedTable.Read.Atom :=
  [.word "Array",.dot,.word "from",.dot,.word "call",.lp,.word ctor,.comma]

def start : List KeyedTable.Read.Atom := [.word "var",.word "result",.semi]

def assign : List KeyedTable.Read.Atom := [.word "result",.eq]

def same : List KeyedTable.Read.Atom := [.word "assert",.dot,.word "sameValue",.lp]

def equal (xs ys : List KeyedTable.Read.Atom) (ts : Tokens) : Option Tokens := do
  endAssertion (← take (same ++ xs ++ [.comma] ++ ys) ts)

def expected (xs : List KeyedTable.Read.Atom) : Reader Datum := fun t => do
  let (v,t) ← datum (← take (same ++ xs ++ [.comma]) t)
  return (v,← endAssertion t)

def instanceOf (x : String) (t : Tokens) : Option Tokens := do
  endAssertion (← take [.word "assert",.lp,.word "result",.word "instanceof",.word x] t)

def small : Reader Nat := fun t => do
  let ⟨.decimal n,_,_⟩::t := t | none
  guard (decide (n ≤ 128))
  return (n,t)

def forward (ts : Tokens) : Option Program := do
  let t ← take (start ++ [.word "function",.word "MyCollection",.lp,.rp,.lc,.word "this",
    .dot,.word "args",.eq,.word "arguments",.semi,.rc]) ts
  let (n,t) ← small (← take (assign ++ fromCall "MyCollection" ++
    [.lc,.word "length",.colon]) t)
  guard (decide (n ≤ 48))
  let t ← take [.rc,.rp,.semi] t
  let (arity,t) ← expected [.word "result",.dot,.word "args",.dot,.word "length"] t
  let (first,t) ← expected [.word "result",.dot,.word "args",.lb,.decimal 0,.rb] t
  let [] ← instanceOf "MyCollection" t | none
  return .forward n arity first

def custom (t : Tokens) : Option Program := do
  let (startVal,t) ← number (← take [.word "var",.word "thisVal",.comma,.word "args",.semi,
    .word "var",.word "callCount",.eq] t)
  let (delta,t) ← number (← take [.semi,.word "var",.word "C",.eq,.word "function",
    .lp,.rp,.lc,.word "thisVal",.eq,.word "this",.semi,.word "args",.eq,.word "arguments",
    .semi,.word "callCount",.word "+="] t)
  let t ← take ([.semi,.rc,.semi] ++ start ++ [.word "var",.word "items",.eq,.lc,.rc,
    .semi,.word "items",.lb,.word "Symbol",.dot,.word "iterator",.rb,.eq,.word "function",
    .lp,.rp,.lc,.word "return",.lc,.word "next",.colon,.word "function",.lp,.rp,.lc,
    .word "return",.lc,.word "done",.colon,.word "true",.rc,.semi,.rc,.rc,.semi,.rc,.semi]) t
  let t ← take (assign ++ fromCall "C" ++ [.word "items",.rp,.semi]) t
  let t ← instanceOf "C" t
  let t ← equal [.word "result",.dot,.word "constructor"] [.word "C"] t
  let (count,t) ← expected [.word "callCount"] t
  let t ← equal [.word "thisVal"] [.word "result"] t
  let (arity,[]) ← expected [.word "args",.dot,.word "length"] t | none
  return .custom startVal delta count arity

def emptyObject (t : Tokens) : Option Program := do
  let [] ← equal (fromCall "Object" ++ [.lb,.rb,.rp,.dot,.word "constructor"])
    [.word "Object"] t | none
  return .emptyObject

def fallback (t : Tokens) : Option Program := do
  let t ← take ([.word "var"] ++ assign ++ fromCall "null" ++ [.lb,.rb,.rp,.semi]) t
  let (len,[]) ← expected [.word "result",.dot,.word "length"] (← instanceOf "Array" t) | none
  return .fallback len

end Read
end JsProof.Test262.IteratorBuild
