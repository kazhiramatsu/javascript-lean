import Test262TypedSetGate

/-!
Target detachment before the call or during offset conversion. The
typed source can itself be detached during conversion, in which case
the target is a direct zero-length allocation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)
open TypedArrays.Species (number)
open Assign (lengthKey indexKey)

open TypedSetGate (Origin Claim Call sample secondary layout isBig Lookup lookup)
open TypedArraySetup (Request Detached)
open TypedArrays.Transfer (branded inspect inspect_iff)
open TypedArrays (Capacity Slots Observe)
abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Moment where
  | before | target | source
  deriving DecidableEq, Repr, Lean.ToExpr

structure Program where
  family : Family
  moment : Moment
  initial : Column
  origin : Origin
  count : Nat
  deriving Repr, Lean.ToExpr

def Program.side (p : Program) := if p.moment = .source then TypedSetGate.Id.typedSrc else targetId

def Program.start (p : Program) : Call :=
  ⟨p.initial,p.origin,if p.moment = .before then .undef else .object TypedSetGate.Id.first,.typeError⟩

def Program.again (p : Program) : Call := ⟨p.initial,.record TypedSetGate.Id.obj,.undef,.typeError⟩

namespace Read
open TypedSetGate.Read (create endOf literal getter)

def detach (what : String) : Parts :=
  [.word "$DETACHBUFFER",.lp,.word what,.dot,.word "buffer",.rp,.semi]

def object (what : String) :=
  binding "calledOffset" ++ [.decimal 0,.semi] ++ binding "obj" ++
  [.lc,.word "valueOf",.colon] ++ simple ++ detach what ++
  [.word "calledOffset",.word "+=",.decimal 1,.semi,.rc,.rc,.semi]

def arg (name : Option String) (src : Column) : Reader Origin := fun t => do
  if let some n := name then return (.other src,← take [.word n] t)
  let (xs,t) ← literal 11 (← take [.lb] t)
  return (.array xs,t)

def set : Parts := raises "TypeError" ++ [.word "sample",.dot,.word "set",.lp]

def close (t : Tokens) : Option Tokens := do
  finish (← take [.rp,.semi,.rc] t)

def before (k : Family) (xs : Column) (t : Tokens) : Option Program := do
  let (origin,t) ← arg none [] (← take (detach "sample" ++ set) t)
  let t ← close t
  let t ← close (← take (set ++ [.word "obj"]) t)
  let some [] := take endOf t | none
  return ⟨k,.before,xs,origin,0⟩

def offset (k : Family) (xs : Column) (source : Bool) (t : Tokens) : Option Program := do
  let variableName := if source then "target" else "src"
  let alloc := (take [.word "var"] t).bind (create k variableName)
  let (name,src,t) ← match alloc with
    | some (ys,t) => some (some variableName,ys,t)
    | none => if source then none else some (none,[],t)
  let what := if source then "target" else "sample"
  let (origin,t) ← arg name src (← take (object what ++ set) t)
  let t ← close (← take [.comma,.word "obj"] t)
  let (count,t) ← nat (← take (same ++ [.word "calledOffset",.comma]) t)
  let some [] := take endOf (← finish t) | none
  return ⟨k,if source then .source else .target,xs,origin,count⟩

end Read

def parse (t : Tokens) : Option Program := do
  if let some t := take TypedSetGate.Read.getter t then
    let (k,t) ← TypedCallback.Read.family t
    let (xs,t) ← TypedSetGate.Read.create k "sample" (← take [.word "var"] t)
    return ← Read.before k xs t
  let (k,t) ← TypedCallback.Read.family t
  let t ← take [.word "var"] t
  if let some t := take [.word "sample",.eq,.word "new",.word "TA",.lp,.rp,.semi] t then
    return ← Read.offset k [] true t
  let (xs,t) ← TypedSetGate.Read.create k "sample" t
  Read.offset k xs false t
end JsProof.Test262.TypedSetDetach
