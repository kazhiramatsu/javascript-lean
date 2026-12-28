import Test262TypedCallbackLength
import ObjectTypedCallbackCount

/-!
Two fresh views with ordinary length shadows and the same family.
The second sample may be initialized before or after resetting the
loop counter. This distinction is immaterial for a private zeroed
buffer and a reset preceding the only observation of that counter.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackCount
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method ret close binding increment)
open TypedArrayFamily (address shared parentNode holderNode)
open Assign (lengthKey)
open TypedCallbackLength (Installation Shadow)
open TypedCallback (FamilyZero sinkId)
open TypedArrays.Callback (Traversal)
open TypedArrays.Callback.Count (Job)


abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

structure Trial where
  size : Nat
  descriptor : Shadow
  map : Bool
  result : Datum
  expected : Nat
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  first : Trial
  second : Trial
  deriving Repr, Lean.ToExpr

namespace Read
open TypedCallbackLength.Read (start)
open TypedCallback.Read (nat)

def size (x : String) : Reader Nat := fun t => do
  let (n,t) ← nat (← take (binding x ++
    [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp]) t)
  return (n,← take [.rp,.rp,.semi] t)

def data (x : String) : Reader Shadow := fun t => do
  let (n,t) ← nat (← take (start [.word x] ++ [.lc,.word "value",.colon]) t)
  return (.data n,← take [.rc,.rp,.semi] t)

def poison (x : String) : Reader Shadow := fun t => do
  let (_,t) ← text (← take (start [.word x] ++ [.lc,.word "get",.colon] ++ simple ++
    [.word "throw",.word "new",.word "Test262Error",.lp]) t)
  return (.poisoned,← take [.rp,.semi,.rc,.rc,.rp,.semi] t)

def loop (name : String) (n : Nat) (shadow : Shadow) : Reader Trial := fun t => do
  let (op,t) ← method (← take [.word name] t)
  guard (op = .forEach ∨ op = .map)
  let t ← increment "loop" (← take simple t)
  let (.give value,t) ← ret false t | none
  let (want,t) ← nat (← take ([.rp,.semi] ++ same ++ [.word "loop",.comma]) t)
  return (⟨n,shadow,decide (op = .map),value,want⟩,← finish t)

def first : Reader Trial := fun t => do
  let (n,t) ← size "sample1" t
  let (d,t) ← data "sample1" (← take (binding "loop" ++ [.decimal 0,.semi]) t)
  loop "sample1" n d t

def second : Reader Trial := fun t => do
  let reset := take [.word "loop",.eq,.decimal 0,.semi]
  let top := reset t
  let (n,t) ← size "sample2" (top.getD t)
  let t ← if top.isSome then some t else reset t
  let (d,t) ← poison "sample2" t
  loop "sample2" n d t

end Read

def parse (t : Tokens) : Option Program := do
  let (f,t) ← family t
  let (x,t) ← Read.first t
  let (y,t) ← Read.second t
  let [] ← take [.rc,.rp,.semi] t | none
  return ⟨f,x,y⟩

def zeros (fam : Family) (n : Nat) : Column := List.replicate n (FamilyZero fam)
def source (fam : Family) (n : Nat) : Sample := ⟨fam,true,false,false,zeros fam n⟩
def Trial.job (fam : Family) (t : Trial) : Job :=
  ⟨t.map,targetId,callbackId,sinkId,.primitive (FamilyZero fam),.primitive t.result,t.size⟩

def Trial.check (fam : Family) (t : Trial) :=
  decide (t.size ≤ 4096 ∧ t.expected = t.size ∧ (t.map = true → t.result = FamilyZero fam))

def verify (p : Program) :=
  (source p.family 1).check && p.first.check p.family && p.second.check p.family
end JsProof.Test262.TypedCallbackCount
