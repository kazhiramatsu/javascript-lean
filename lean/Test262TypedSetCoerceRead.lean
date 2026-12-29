import Test262TypedSetOffsetRead
import Test262TypedSetOffsetCoerce

/-!
Array-like input literals include two variable references, primitive
elements and freshly allocated nested arrays. The direct target
length refers to the source. The expected length and values are read
from a distinct constructor argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetCoerce
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout target targetId)
open KeyedTable.Read (Reader take text datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family binding same finish)
open TypedSetStore (Hooks State Memory)
open TypedArrays.Transfer (Context End Ops Runs)
open TypedSetStore (Concrete Representative image)
open TypedSetGate (isBig)
open TypedArrayIndex (Sample Prepared)

abbrev Tokens := Lex.Tokens
def lexAll := TypedSetOffset.lexAll

inductive Item where
  | scalar (d : Datum)
  | first | second
  | array (value : Option Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  kind : Family
  first : Datum
  second : Datum
  values : List Item
  expected : Column
  deriving Repr, Lean.ToExpr

def item : Reader Item := fun t => do
  if let some t := take [.word "obj1"] t then return (.first,t)
  if let some t := take [.word "obj2"] t then return (.second,t)
  if let some t := take [.lb,.rb] t then return (.array none,t)
  if let some t := take [.lb,.decimal 0,.rb] t then return (.array (some false),t)
  if let some t := take [.lb,.decimal 1,.rb] t then return (.array (some true),t)
  let (x,t) ← datum t
  return (.scalar x,t)

def elements : Nat → Reader (List Item)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (x,t) ← item t
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← elements n (← take [.comma] t)
    return (x::xs,t)

def object (name method : String) : Reader Datum := fun t => do
  let t ← take [.lc,.word method] (← take (binding name) t)
  let (d,t) ← TypedSetOffset.returns t
  return (d,← take [.rc,.semi] t)

def comparison (t : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.lp,.word "compareArray",.lp,.word "sample",.comma,.word "expected"] t
  let t ← take [.rp,.comma,.str (ascii "sample: ["),.plus,.word "sample",.plus] t
  take [.str (ascii "], expected: ["),.plus,.word "expected",.plus,.str (ascii "]"),.rp,.semi] t

def parse (t : Tokens) : Option Program := do
  let (k,t) ← family t
  let (first,t) ← object "obj1" "valueOf" t
  let (second,t) ← object "obj2" "toString" t
  let (xs,t) ← elements 11 (← take [.lb] (← take (binding "arr") t))
  let t ← take (binding "sample") (← take [.semi] t)
  let t ← take [.word "new",.word "TA",.lp,.word "arr",.dot,.word "length",.rp,.semi] t
  let (expected,t) ← TypedSetOffset.Read.create (← take (binding "expected") t)
  let t ← take [.word "sample",.dot,.word "set",.lp,.word "arr",.rp,.semi] t
  let (_,[]) ← TypedSetOffset.Read.endOf (← comparison t) | none
  return ⟨k,first,second,xs,expected⟩
end JsProof.Test262.TypedSetCoerce
