import Test262TypedInPlaceSurfaceRetain
import Test262TypedInPlaceSurfaceString

/-!
Keep every primitive assignment, matching assertion and Sort input/output
in the parsed program. A function expression followed by another identifier
needs a semicolon or line terminator after the closing brace.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInPlaceSurface
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Mirror (window upper exchange)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized lane)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open TypedSearch (KeyProof)
open TypedSwaps (Row Cells Blank Common Complete Steps)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout bufferId targetId target secondId)
open TypedArrayBrands (Entry resolve number)
open TypedSpan (Every every)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat family)
open TypedArrayIndex (Classified fetch)
open TypedArrayOrdinary (allowed allowed_iff)
open TypedCtorNew (Source Made)
open TypedColumn (ready built witness input normalize)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Area where
  | props | primitive
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Body where
  | props (description : Text) (n : Nat) (written : Fields) (expected : Fields)
  | primitive (xs : Column) (ys : Column) (called : Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  body : Body
  deriving Repr, Lean.ToExpr

namespace Read

def endAll : Parts := [.rc,.comma,.word "null",.comma,.word "null",.comma,.lb,
  .str (ascii "immutable"),.rb,.rp,.semi]

def ctor : Parts := [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp]
def call (method : String) : Parts := [.word "sample",.dot,.word method,.lp,.rp,.semi]
def write (k : Parts) : Reader Datum := fun t => do
  let (v,t) ← datum (← take ([.word "sample"] ++ k ++ [.eq]) t)
  return (v,← take [.semi] t)

def expect (k : Parts) : Reader Datum := fun t => do
  let (v,t) ← datum (← take (same ++ [.word "result"] ++ k ++ [.comma]) t)
  return (v,← finish t)

def fields (r : Parts → Reader Datum) : Reader Fields := fun t => do
  let (x,t) ← r [.dot,.word "foo"] t
  let (y,t) ← r [.dot,.word "bar"] t
  let (z,t) ← r [.lb,.word "s",.rb] t
  return (⟨x,y,z⟩,t)

def props (t : Tokens) : Option Program := do
  let (d,t) ← text (← take (binding "s" ++ [.word "Symbol",.lp]) t)
  let (f,t) ← family (← take [.rp,.semi] t)
  let (n,t) ← nat (← take ([.word "var",.word "sample",.comma,.word "result",.semi,
    .word "sample",.eq] ++ ctor) t)
  let (written,t) ← fields write (← take [.rp,.rp,.semi] t)
  let (expected,t) ← fields expect (← take ([.word "result",.eq] ++ call "reverse") t)
  let [] ← take endAll t | none
  return ⟨f,.props d n written expected⟩

def numeric : Datum → Bool
  | .big _ | .number _ => true
  | _ => false

def values : Nat → Reader Column
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← datum t
    guard (numeric x)
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← values n (← take [.comma] t)
    return (x::xs,t)

def terminate : Tokens → Option Tokens
  | ⟨.semi,_,_⟩::t => some t
  | a::t => if a.line then some (a::t) else none
  | [] => none

def primitive (t : Tokens) : Option Program := do
  let (owner,t) ← word (← take (binding "toStringCalled" ++ [.word "false",.semi]) t)
  let t ← take [.dot,.word "prototype",.dot,.word "toString",.eq,.word "function",
    .lp,.rp,.lc,.word "toStringCalled",.eq,.word "true",.semi,.rc] t
  let (f,t) ← family (← terminate t)
  guard (owner = if f = .big then "BigInt" else "Number")
  let (xs,t) ← values 10 (← take (binding "sample" ++ ctor ++ [.lb]) t)
  let (.flag invoked,t) ← datum (← take ([.rp,.rp,.semi] ++ binding "result" ++ call "sort" ++
    same ++ [.word "toStringCalled",.comma]) t) | none
  let (ys,t) ← values 10 (← take [.word "assert",.lp,.word "compareArray",.lp,
    .word "result",.comma,.lb] (← finish t))
  let [] ← take endAll (← finish (← take [.rp] t)) | none
  return ⟨f,.primitive xs ys invoked⟩

end Read

def parse : Area → Tokens → Option Program
  | .props => Read.props
  | .primitive => Read.primitive
end JsProof.Test262.TypedInPlaceSurface
