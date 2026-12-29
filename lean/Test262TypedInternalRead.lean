import Test262TypedJoin
import Test262TypedCallbackLengthRead

/-!
A common length shadow on the shared, concrete and instance levels.
The only accepted helper filter is passthrough. Every method-specific
observation must be present in source order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInternal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open TypedArrays.Join (Joined)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Sequence sequence)
open TypedCallbackLength (Installation Shadow parent concrete installation chain)
open TypedCallbackLength.Read (prologue namedDescriptor proto view fixedFactory)
open Properties (Applied)
open Assign (lengthKey)
open TypedArrays.Window (Method Request Span Bound)
open TypedWindow (output rebase post)

abbrev Tokens := Lex.Tokens
def lexAll := TypedWindow.lexAll

inductive Action where
  | join
  | slice (x y : Datum)
  deriving Repr, Lean.ToExpr

def Action.name : Action → String
  | .join => "join"
  | .slice .. => "slice"

structure Program where
  input : Input
  action : Action
  reads : Nat
  deriving Repr, Lean.ToExpr

namespace Read

def install := namedDescriptor (proto "TA") ++ namedDescriptor view

def counter : Reader Nat := fun t => do
  let (n,t) ← nat (← take (same ++ [.word "getCalls",.comma]) t)
  return (n,← finish t)

def value (i : Nat) : Reader Datum := fun t => do
  let (d,t) ← datum (← take (same ++ [.word "result",.lb,.decimal i,.rb,.comma]) t)
  return (d,← finish t)

def called : Reader String := fun t => do
  let (m,t) ← word (← take (binding "result" ++ [.word "sample",.dot]) t)
  return (m,← take [.lp,.rp,.semi] t)

def claims (m : String) : Reader Action := fun t => do
  if m = "join" then
    let t ← take [.word "assert",.dot,.word "notSameValue",.lp,.word "result",.comma,.str []] t
    return (.join,← finish t)
  guard (m = "slice")
  let (x,t) ← value 0 t
  let (y,t) ← value 1 t
  let t ← take (same ++ [.word "result",.dot,.word "hasOwnProperty",.lp,.decimal 2,
    .rp,.comma,.word "false"]) t
  return (.slice x y,← finish t)

end Read

def parse (t : Tokens) : Option Program := do
  let (input,t) ← TypedSpecies.Read.input (← prologue t)
  let (m,t) ← Read.called (← take Read.install t)
  let (count,t) ← Read.counter t
  let (action,t) ← Read.claims m t
  let [] ← take fixedFactory t | none
  return ⟨input,action,count⟩
end JsProof.Test262.TypedInternal
