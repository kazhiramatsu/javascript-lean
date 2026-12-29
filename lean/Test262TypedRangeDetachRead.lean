import Test262TypedRange
import ObjectArrayDenseFill
import ObjectPrototype

/-!
A source-level observer for argument conversions that detach the
current receiver, including optional replacement of its prototype.
Both declaration orders of the scratch array are supported.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot exactCell)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Ranges (Request Plan Ops Runs prepare live original)
open TypedSetGate (isBig)
open ArrayRange (Copy)

open TypedRange (operations Lookup method filler copy_lookup fill_lookup Roster roster)
open TypedArraySetup (tracks plan perform maximum selected_mutable Detached)
open TypedArrays (Capacity validate)

abbrev Tokens := Lex.Tokens
def lexAll := TypedRange.lexAll

inductive Initialization where
  | count
  | dense (value : Nat)
  deriving Repr, Lean.ToExpr

structure Hook where
  change : Bool
  result : Nat
  deriving Repr, Lean.ToExpr

structure Program where
  count : Nat
  init : Initialization
  hook : Hook
  request : Request
  deriving Repr, Lean.ToExpr

def holder := 7
def callback := 6
def typed := 5
def array := 2

namespace Read

def limit : Reader Nat
  | ⟨.decimal n,_,_⟩::t => if n ≤ 65536 then some (n,t) else none
  | _ => none

def hook (id : String) : Reader Hook := fun t => do
  let t ← take [.word "function",.word "detachAndReturnIndex",.lp,.rp,.lc,
    .word "$DETACHBUFFER",.lp,.word id,.dot,.word "buffer",.rp,.semi] t
  let set := take [.word "Object",.dot,.word "setPrototypeOf",.lp,.word id,
    .comma,.word "array",.rp,.semi] t
  let (n,t) ← limit (← take [.word "return"] (set.getD t))
  return (⟨set.isSome,n⟩,← take [.semi,.rc] t)

def argument : Reader V := fun t => do
  if let some t := take [.lc,.word "valueOf",.colon,.word "detachAndReturnIndex",.rc] t then
    return (.object holder,t)
  let (n,t) ← limit t
  return (num n,t)

def invocation (id method : String) : Reader (V × V × V) := fun t => do
  let t ← take (raises "TypeError" ++ [.word id,.dot,.word method,.lp]) t
  let (x,t) ← argument t
  let (a,t) ← argument (← take [.comma] t)
  let (b,t) ← argument (← take [.comma] t)
  return ((x,a,b),← finish (← take [.rp,.semi,.rc] t))

def initArray := binding "array" ++ [.lb,.rb,.semi]

def setup : Reader Hook := fun t => do
  if let some t := take initArray t then hook "ta" t
  else
    let (h,t) ← hook "ta" t
    return (h,← take initArray t)

def copy : Reader Program := fun t => do
  let (h,t) ← setup (← take [.word "var",.word "ta",.semi] t)
  let (n,t) ← limit (← take [.word "array",.dot,.word "length",.eq] t)
  let (v,t) ← limit (← take [.semi,.word "array",.dot,.word "fill",.lp] t)
  guard (v ≤ 10)
  let t ← take [.comma,.decimal 0,.rp,.semi,.word "ta",.eq,.word "new",.word "TA",.lp,
    .word "makeCtorArg",.lp,.word "array",.rp,.rp,.semi] t
  let ((d,s,e),t) ← invocation "ta" "copyWithin" t
  return (⟨n,.dense v,h,.copyWithin d s e⟩,t)

def fill : Reader Program := fun t => do
  let (n,t) ← limit (← take (binding "sample" ++ [.word "new",.word "TA",.lp,
    .word "makeCtorArg",.lp]) t)
  let (h,t) ← hook "sample" (← take [.rp,.rp,.semi] t)
  guard (!h.change)
  let ((v,s,e),t) ← invocation "sample" "fill" t
  return (⟨n,.count,h,.fill v s e⟩,t)

end Read

def parse (t : Tokens) : Option Program := do
  let (.numeric,t) ← TypedCallback.Read.family t | none
  let (p,t) ← Read.fill t <|> Read.copy t
  let [] ← take TypedSetGate.Read.endOf t | none
  return p
end JsProof.Test262.TypedRangeDetach
