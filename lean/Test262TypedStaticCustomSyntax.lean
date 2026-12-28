import Test262TypedStaticStoreBytes

/-!
Custom constructors may return one pre-existing typed array for several
successive calls. An epoch starts with a fresh declaration or replacement.
The short-returning constructor allocates afresh on every invocation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticCustom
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

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

structure Call where
  intrinsic : Bool
  input : Source
  deriving Repr, Lean.ToExpr

structure Epoch where
  capacity : Nat
  first : Call
  again : Option Call
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  short : Bool
  tasks : List Epoch
  deriving Repr, Lean.ToExpr

namespace Read

abbrev Sources := Option (Source × Source)

def fields : Nat → Reader (List (Text × V))
  | 0,_ => none
  | n+1,t => do
    let some (k,t) := nat t | return ([],t)
    guard (k < 10)
    let (x,t) ← TypedStaticValues.Read.item false (← take [.colon] t)
    let (xs,t) ← fields n (← take [.comma] t)
    return (([48+k],x)::xs,t)

def setup : Reader Sources := fun t => do
  let some t := take (binding "sourceItor") t | return (none,t)
  let (arr,t) ← TypedStaticValues.Read.array false t
  let (keys,t) ← fields 11 (← take ([.semi] ++ binding "sourceObj" ++ [.lc]) t)
  let (len,t) ← nat (← take [.word "length",.colon] t)
  guard (len ≤ 10)
  return (some (arr,.ordinary keys len),← take [.rc,.semi] t)

def alloc : Reader Nat := fun t => do
  let (n,t) ← nat (← take [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp] t)
  return (n,← take [.rp,.rp,.semi] t)

def args (src : Sources) (name : String) : Reader Source := fun t => do
  match src with
  | some (arr,obj) =>
    guard (name = "from")
    let (which,t) ← word t
    let t ← take [.rp] t
    if which = "sourceItor" then return (arr,t)
    guard (which = "sourceObj")
    return (obj,t)
  | none =>
    guard (name = "of")
    let (args,t) ← TypedStaticValues.Read.args false 11 t
    return (.items args,t)

def invoke (src : Sources) (short : Bool) : Reader Call := fun t => do
  let t ← take (if short then raises "TypeError" else [.word "result",.eq]) t
  let (root,t) ← word t
  guard (root = "TA" ∨ root = "TypedArray")
  let (name,t) ← word (← take [.dot] t)
  let t ← take [.dot,.word "call",.lp,.word "ctor",.comma] t
  let (input,t) ← args src name t
  let t ← take [.semi] t
  let t ← take (if short then [.rc] else same ++ [.word "result",.comma,.word "custom"]) t
  return (⟨decide (root = "TypedArray"),input⟩,← finish t)

def returned (t : Tokens) : Option Tokens := do
  let t ← take (binding "ctor" ++ simple ++ [.word "return"]) t
  let ⟨_,_,false⟩::_ := t | none
  return t

def reuse (src : Sources) (capacity : Nat) : Reader Epoch := fun t => do
  let (a,t) ← invoke src false t
  let (b,t) ← invoke src false t
  return (⟨capacity,a,some b⟩,t)

def success (src : Sources) : Reader (List Epoch) := fun t => do
  let t ← take ([.word "var",.word "result",.semi] ++ binding "custom") t
  let (n,t) ← alloc t
  let t ← take [.word "custom",.semi,.rc,.semi] (← returned t)
  let (a,t) ← reuse src n t
  if let some t := take [.word "custom",.eq] t then
    let (m,t) ← alloc t
    let (b,t) ← reuse src m t
    return ([a,b],t)
  return ([a],t)

def failure (src : Sources) : Reader (List Epoch) := fun t => do
  let (n,t) ← alloc (← returned t)
  let (a,t) ← invoke src true (← take [.rc,.semi] t)
  let some (b,t) := invoke src true t | return ([⟨n,a,none⟩],t)
  return ([⟨n,a,none⟩,⟨n,b,none⟩],t)

end Read

def parse (t : Tokens) : Option Program := do
  let (outer,t) ← Read.setup t
  let ((family,true),t) ← TypedStaticValues.Read.family t | none
  let (inner,t) ← Read.setup t
  guard (outer.isNone || inner.isNone)
  let src := outer <|> inner
  if let some (tasks,t) := Read.failure src t then
    let [] ← take [.rc,.rp,.semi] t | none
    return ⟨family,true,tasks⟩
  let (tasks,t) ← Read.success src t
  let [] ← take [.rc,.comma,.word "null",.comma,.word "null",.comma,
    .lb,.str (ascii "immutable"),.rb,.rp,.semi] t | none
  return ⟨family,false,tasks⟩
end JsProof.Test262.TypedStaticCustom
