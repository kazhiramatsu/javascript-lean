import Test262TypedImmutableGate
import Test262BigIntRadix

/-!
Two dense string inputs, explicit variable bindings for the
indexed reads, and the expected descriptor on each numeric property.
Each checked assertion keeps the actual source attributes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Protection World)
open TypedArrayFamily (Family Features Visits)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView)
open ByteConversions (Column atIndex)
open ForOf.Resize (scalar)
open TypedImmutableGate (full Prepared Converted build prepare)
open Assign (indexKey)
open KeyedTable.Read (take text Reader)
open TypedCallback.Read (binding finish)
open TypedImmutableGate.Read (construct compare onlyImmutable)

abbrev Tokens := Lex.Tokens
def lexAll := TypedImmutableGate.lexAll

structure Flags where
  configurable : Bool
  enumerable : Bool
  writable : Bool
  deriving Repr, Lean.ToExpr, DecidableEq

structure Cell where
  raw : Text
  expected : Text
  flags : Flags
  deriving Repr, Lean.ToExpr

def Cell.number (c : Cell) := BigIntRadix.read 10 c.raw

structure Program where
  left : Cell
  right : Cell
  deriving Repr, Lean.ToExpr

def Program.cells (p : Program) (e : Element) : Column :=
  [scalar e p.left.number,scalar e p.right.number]

def Program.arguments (p : Program) : Column := [.text p.left.raw,.text p.right.raw]

namespace Read

def start : Reader (Text × Text) := fun t => do
  let t ← take [.word "testWithAllTypedArrayConstructors",.lp,.word "function",
    .lp,.word "TA",.comma,.word "makeCtorArg",.rp,.lc] t
  let ([.text a,.text b],t) ← construct (← take (binding "sample") t) | none
  return ((a,b),t)

def lane (name : String) (i : Nat) (t : Tokens) : Option Tokens := do
  take [.word "sample",.lb,.decimal i,.rb,.semi] (← take (binding name) t)

def printed : Reader (Text × Text) := fun t => do
  let t ← take [.lb,.word "String",.lp,.word "value0",.rp,.comma] (← compare t)
  let t ← take [.word "String",.lp,.word "value1",.rp,.rb,.comma,.lb] t
  let (a,t) ← text t
  let (b,t) ← text (← take [.comma] t)
  return ((a,b),← finish (← take [.rb] t))

def field (name : String) : Reader Bool := fun t => do
  let t ← take [.comma,.word name,.colon] t
  let (v,t) ← KeyedTable.Read.word t
  match v with
  | "true" => return (true,t)
  | "false" => return (false,t)
  | _ => none

def verify (name : String) (units : Text) : Reader Flags := fun t => do
  let t ← take [.word "verifyProperty",.lp,.word "sample",.comma,.str units,.comma] t
  let t ← take [.lc,.word "value",.colon,.word name] t
  let (c,t) ← field "configurable" t
  let (e,t) ← field "enumerable" t
  let (w,t) ← field "writable" t
  return (⟨c,e,w⟩,← take [.rc,.rp,.semi] t)

end Read

def parse (t : Tokens) : Option Program := do
  let ((a,b),t) ← Read.start t
  let t ← Read.lane "value1" 1 (← Read.lane "value0" 0 t)
  let ((u,v),t) ← Read.printed t
  let (x,t) ← Read.verify "value0" [48] t
  let (y,t) ← Read.verify "value1" [49] t
  let [] ← onlyImmutable t | none
  return ⟨⟨a,u,x⟩,⟨b,v,y⟩⟩
end JsProof.Test262.TypedImmutableDescriptor
