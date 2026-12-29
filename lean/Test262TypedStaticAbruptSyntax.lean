import Test262TypedPrimitive
import Test262TypedStaticStoreBytes

/-!
Two traces are recognized. In from, the mapper remembers an object
that will throw during conversion. In of, two valueOf callbacks write
a marker, and the second callback then throws.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticAbrupt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Context Input Frame Phase End Ops Runs run)
open TypedArrays.Species (number)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)


open TypedStaticGate (Method)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Encoding Update)
open TypedArraySetup (Request)

open Iteration.Indexed (Cursor)
open TypedStaticGate (iteratorKey ordinary errorObject intrinsic concrete)
open TypedColumn (normalize image)
open TypedArrays.Static (Compatible)

open TypedArrayIndex (Snapshot region successive)
open TypedArraySetup (factories)
open DataViews (replay recorded)
open TypedStaticValues (State Memory Batch Source)

open TypedStaticStore (slots request record Valid Committed)

open TypedStaticValues (mapId unsupported exception)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Action where
  | from (first last : Datum)
  | ofItems (first : Datum) (start stop expected : Text)
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  action : Action
  deriving Repr, Lean.ToExpr

namespace Read

def object (name : String) := binding name ++
  [.lc,.word "valueOf",.lp,.rp,.lc]

def endObject : Parts := [.rc,.rc,.semi]
def mark : Parts := [.word "lastValue",.eq]
def falseValue : Parts := [.word "false",.semi]

def source : Reader (Datum × Datum) := fun t => do
  let (x,t) ← datum (← take (binding "source" ++ [.lb]) t)
  let (y,t) ← datum (← take [.comma,.word "obj",.comma] t)
  return ((x,y),← take [.rb,.semi] t)

def fromCall (mapper : Bool) : Tokens → Option Tokens := fun t => do
  let t ← take (raises "Test262Error" ++ [.word "TA",.dot,.word "from",.lp,.word "source"]) t
  let t ← take (if mapper then [.comma,.word "mapfn"] else []) t
  finish (← take [.rp,.semi,.rc] t)

def last : Parts := [.word "var",.word "lastValue",.semi]

def fromArray (t : Tokens) : Option Program := do
  let t ← take (object "obj" ++ thrower ++ endObject) t
  let prior := source t
  let ((family,false),t) ← TypedStaticValues.Read.family ((prior.map Prod.snd).getD t) | none
  let ((x,y),t) ← match prior with
    | some (pair,_) => some (pair,t)
    | none => source t
  let t ← take (last ++ binding "mapfn" ++ [.word "function",.lp,.word "kValue",.rp,.lc] ++
    mark ++ [.word "kValue",.semi,.word "return"]) t
  let ⟨.word "kValue",_,false⟩::t := t | none
  let t ← fromCall true (← take [.semi,.rc,.semi] t)
  let t ← finish (← take (same ++ [.word "lastValue",.comma,.word "obj"]) t)
  let [] ← take ending (← fromCall false t) | none
  return ⟨family,.from x y⟩

def items : Reader (Datum × Text × Text) := fun t => do
  let (a,t) ← text (← take (object "obj1" ++ mark) t)
  let t ← take [.semi,.word "return"] t
  let ⟨_,_,false⟩::_ := t | none
  let (v,t) ← datum t
  let (b,t) ← text (← take ([.semi] ++ endObject ++ object "obj2" ++ mark) t)
  return ((v,a,b),← take ([.semi] ++ thrower ++ endObject) t)

def ofItems (t : Tokens) : Option Program := do
  let header := take last t
  let prior := header.bind items
  let ((family,false),t) ← TypedStaticValues.Read.family ((prior.map Prod.snd).getD t) | none
  let ((v,a,b),t) ← match prior with
    | some (objects,_) => (take (mark ++ falseValue) t).map fun r => (objects,r)
    | none => (take (binding "lastValue" ++ falseValue) t).bind items
  let t ← finish (← take (raises "Test262Error" ++
    [.word "TA",.dot,.word "of",.lp,.word "obj1",.comma,.word "obj2",.comma,
     .word "obj1",.rp,.semi,.rc]) t)
  let (expected,t) ← text (← take (same ++ [.word "lastValue",.comma]) t)
  let [] ← take ending (← finish t) | none
  return ⟨family,.ofItems v a b expected⟩

end Read

def parse (t : Tokens) := Read.fromArray t <|> Read.ofItems t
end JsProof.Test262.TypedStaticAbrupt
