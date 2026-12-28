import Test262IteratorResize
import ObjectArrayCallbackTrace
import ObjectArrayFromWrites
import ObjectArraySpecies

/-!
Borrowed Array.prototype callback methods over resizable typed
array views. Preserve all inputs to the helper and the wrapper's
actual return value separately from the assertion about call results.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Fill written extent Region Site Change owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site)
open Assign (lengthKey indexKey)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorResize.lexAll

inductive Reply where
  | success | negative | same
  deriving Repr, Lean.ToExpr

structure Handler where
  fold : Bool
  answer : Reply
  deriving Repr, Lean.ToExpr

inductive Expected where
  | ignore
  | value (v : Datum)
  | truth (negated : Bool)
  | empty
  deriving Repr, Lean.ToExpr

structure Case where
  view : Site
  change : Change
  method : Method
  handler : Handler
  seed : Option Text
  result : Expected
  values : List Datum
  deriving Repr, Lean.ToExpr

structure Program where
  cases : List Case
  deriving Repr, Lean.ToExpr

namespace Read

def method : String → Option Method
  | "every" => some .every
  | "some" => some .someOf
  | "forEach" => some .forEach
  | "map" => some .map
  | "filter" => some .filter
  | "find" => some .find
  | "findLast" => some .findLast
  | "findIndex" => some .findIndex
  | "findLastIndex" => some .findLastIndex
  | "reduce" => some .reduce
  | "reduceRight" => some .reduceRight
  | _ => none

def functionName (wrapped : Bool) :=
  if wrapped then "CollectResize" else "ResizeMidIteration"

def collect := take [.word "CollectValuesAndResize",.lp,.word "n",.comma,.word "values",.comma,
  .word "rab",.comma,.word "resizeAfter",.comma,.word "resizeTo",.rp,.semi]

def handler (wrapped : Bool) : Reader Handler := fun t => do
  let t ← take [.word "function",.word (functionName wrapped),.lp] t
  let fold := take [.word "acc",.comma] t
  let t ← take [.word "n",.rp,.lc] (fold.getD t)
  if let some t := take [.word "return"] t then
    let t ← collect t
    return (⟨fold.isSome,.success⟩,← take [.rc] t)
  let (answer,t) ← word (← take [.word "return"] (← collect t))
  let reply ← match answer with
    | "false" => some Reply.negative
    | "n" => some .same
    | _ => none
  return (⟨fold.isSome,reply⟩,← take [.semi,.rc] t)

def helper := take [.word "function",.word "ArrayFindHelper",.lp,.word "ta",.comma,.word "p",
  .rp,.lc,.word "return",.word "Array",.dot,.word "prototype",.dot,.word "find",.dot,.word "call",
  .lp,.word "ta",.comma,.word "p",.rp,.semi,.rc]

def shared := take [.word "let",.word "values",.semi,.word "let",.word "rab",.semi,
  .word "let",.word "resizeAfter",.semi,.word "let",.word "resizeTo",.semi]

def items : Nat → Reader (List Datum)
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (d,t) ← datum t
    if let some t := take [.rb] t then return ([d],t)
    let (ds,t) ← items fuel (← take [.comma] t)
    return (d::ds,t)

def compare := take [.word "assert",.dot,.word "compareArray",.lp]
def same := take [.word "assert",.dot,.word "sameValue",.lp]

def values : Reader (List Datum) := fun t => do
  let (xs,t) ← items 9 (← take [.word "values",.comma,.lb] (← compare t))
  return (xs,← take [.rp,.semi] t)

end Read
end JsProof.Test262.IteratorResizeCallback
