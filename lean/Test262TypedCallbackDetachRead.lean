import Test262TypedCallbackChangeRead

/-!
Require a genuine strict-equality token and preserve the source order
of the two independent local initializers. Test the method class
separately to keep the two include orderings disjoint.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackDetach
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
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedCallbackChange (Step Task Ran)
abbrev Tokens := Lex.Tokens
def lexAll := TypedCallbackChange.lexAll

structure Program where
  family : Family
  cells : Column
  method : Method
  seed : Option Datum
  result : Datum
  count : Nat
  deriving Repr, Lean.ToExpr

def predicate : Method → Bool
  | .find | .findIndex | .findLast | .findLastIndex => true
  | _ => false

namespace Read
open TypedCallback.Read (increment nat)
open TypedCallbackChange.Read (seed ending)

def strictEqual : Tokens → Option Tokens
  | ⟨.equal true false,_,_⟩::t => some t
  | _ => none

def first (t : Tokens) : Option Tokens := do
  let t ← take [.word "if",.lp,.word "loops"] t
  take [.decimal 0,.rp,.lc] (← strictEqual t)

def detach : TypedCallback.Parts :=
  [.word "$DETACHBUFFER",.lp,.word "sample",.dot,.word "buffer",.rp,.semi]

def loops := take (binding "loops" ++ [.decimal 0,.semi])

def init (f : Family) : Reader Column := fun t => do
  if let some t := loops t then return ← named f "sample" t
  let (xs,t) ← named f "sample" t
  return (xs,← loops t)

def count : Reader Nat := fun t => do
  let (n,t) ← nat (← take (same ++ [.word "loops",.comma]) t)
  return (n,← finish t)

def program (search : Bool) (t : Tokens) : Option Program := do
  let (f,t) ← family t
  let (xs,t) ← init f t
  let (m,t) ← method (← take [.word "sample"] t)
  guard (predicate m = search ∧ m ≠ .filter)
  let t ← first (← take simple t)
  let t ← increment "loops" (← take (detach ++ [.rc]) t)
  let (.give d,t) ← ret false t | none
  let (seed,t) ← seed m t
  let (n,t) ← count t
  ending t
  return ⟨f,xs,m,seed,d,n⟩

end Read

def parse := Read.program false
end JsProof.Test262.TypedCallbackDetach
