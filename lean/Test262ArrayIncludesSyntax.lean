import Test262IteratorStreamOperands
import ObjectArrayIncludes
import ObjectProxyDispatch
import ObjectDefineProperty
import Test262ArrayEdgeFold
import Test262IteratorCellsCompare
import Test262CompoundNumbers

/-!
Array.prototype.includes, ECMA-262 §23.1.3.16. The call target is
either captured once or obtained from each fresh empty array. The
read trap receives the raw key before the numeric multiplication.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayIncludes
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (binding value)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool eq3)
open ArrayPrepare.Read (small raises endRaises)
open ArraySearch (Method Request Query Trail Visits Searches)
open Proxies (Link)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorCells.lexAll

structure Check where
  needle : Datum
  want : Bool
  deriving Repr, Lean.ToExpr

structure Logged where
  check : Check
  keys : List Text
  deriving Repr, Lean.ToExpr

structure Effect where
  first : Nat × Datum
  second : Nat × Datum
  returned : Datum
  length : Number
  deriving Repr, Lean.ToExpr

structure Trap where
  length : Number
  multiplier : Number
  deriving Repr, Lean.ToExpr

inductive Program where
  | nullish (cases : List (Datum × Datum))
  | proxy (trap : Trap) (cases : List Logged)
  | accessor (effect : Effect) (cases : List Check) (observed : Nat × Datum)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .proxy .. => true
  | _ => false

namespace Read

def check (obj : String) : Reader Check := fun t => do
  let (x,t) ← value (← take (same ++ [.lb,.rb,.dot,.word "includes",.dot,
    .word "call",.lp,.word obj,.comma]) t)
  let (b,t) ← bool (← take [.rp,.comma] t)
  return (⟨x,b⟩,← endAssertion t)

def pair : Reader (Datum × Datum) := fun t => do
  let (d,t) ← value (← take (raises "TypeError" ++ [.word "includes",.dot,
    .word "call",.lp]) t)
  guard (decide (d = .undef ∨ d = .null))
  let (x,t) ← value (← take [.comma] t)
  return ((d,x),← endRaises (← take [.rp] t))

def logged : Reader Logged := fun t => do
  let (c,t) ← check "p" (← take [.word "calls",.eq,.lb,.rb,.semi] t)
  let (xs,t) ← IteratorStream.Read.commaList text .rb 18 (← take
    [.word "assert",.dot,.word "compareArray",.lp,.word "calls",.comma,.lb] t)
  return (⟨c,xs⟩,← endAssertion t)

def trap : Reader Trap := fun t => do
  let t ← take ([.word "var",.word "calls",.semi] ++ binding "obj" ++
    [.lc,.rc,.semi] ++ binding "p" ++ [.word "new",.word "Proxy",.lp,.word "obj",.comma,
      .lc,.word "get",.colon,.word "function",.lp,.word "_",.comma,.word "key",.rp,.lc,
      .word "calls",.dot,.word "push",.lp,.word "key",.rp,.semi,.word "if",.lp,.word "key"]) t
  let (n,t) ← number (← returned (← take [.str (Assignments.ascii "length"),.rp,.lc] (← eq3 t)))
  let (a,t) ← number (← take [.word "key",.word "*"] (← returned (← take [.semi,.rc] t)))
  return (⟨n,a⟩,← take [.semi,.rc,.rc,.rp,.semi] t)

end Read
end JsProof.Test262.ArrayIncludes
