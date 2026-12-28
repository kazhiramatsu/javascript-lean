import Test262ArrayAt
import ObjectArrayCopyTrace
import ObjectArraySort

/-!
Copying methods in ECMA-262 (2025) §§23.1.3.33–35 and 39. The reader
preserves omitted arguments. This fragment excludes comparators and
catches no unknown call as a thrown value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
abbrev Reply := Outcome State V
def lexAll := IteratorCells.lexAll

inductive Method where
  | reversed | spliced | replaced | sorted
  deriving Repr, Lean.ToExpr, DecidableEq

def Method.text : Method → String
  | .reversed => "toReversed"
  | .spliced => "toSpliced"
  | .replaced => "with"
  | .sorted => "toSorted"

def Method.range : Method → Option ArrayRange.Method
  | .reversed => some .toReversed
  | .spliced => some .toSpliced
  | .replaced => some .withIndex
  | .sorted => none

structure Call where
  method : Method
  args : List Datum
  deriving Repr, Lean.ToExpr

inductive Width where
  | constant (value : Datum)
  | hook (answer : Datum)
  deriving Repr, Lean.ToExpr

structure Sized where
  width : Width
  entries : List (Nat × Datum)
  call : Call
  want : Elements
  deriving Repr, Lean.ToExpr

inductive Program where
  | nullish (cases : List (Datum × Call))
  | species (left : Elements) (first : Call) (right : Elements) (last : Call)
  | width (cases : List Sized)
  | abrupt (xs : Elements) (v : Datum)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .width .. => true
  | _ => false

namespace Read

def method : Reader Method := fun tokens => do
  let (name,t) ← word tokens
  match name with
  | "toSpliced" => return (.spliced,t)
  | "toReversed" => return (.reversed,t)
  | "toSorted" => return (.sorted,t)
  | "with" => return (.replaced,t)
  | _ => none

def delegate : Reader Method := fun ts => do
  let (m,t) ← method (← take [.word "Array",.dot,.word "prototype",.dot] ts)
  return (m,← take [.dot,.word "call",.lp] t)

def arguments : Nat → Reader (List Datum)
  | 0,_ => none
  | n+1,t => do
    let (v,t) ← value t
    if let some t := take [.rp] t then return ([v],t)
    let (xs,t) ← arguments n (← take [.comma] t)
    return (v::xs,t)

def finish (m : Method) (borrowed : Bool) : Reader Call := fun t => do
  if let some t := take [.rp] t then return (⟨m,[]⟩,t)
  guard (m ≠ .sorted)
  let t ← if borrowed then take [.comma] t else some t
  let (xs,t) ← arguments 10 t
  return (⟨m,xs⟩,t)

def direct (holder : String) : Reader Call := fun t => do
  let (m,t) ← method (← take [.word holder,.dot] t)
  finish m false (← take [.lp] t)

def nilReceiver : Reader (Datum × Call) := fun t => do
  let (m,t) ← delegate (← ArrayAt.Read.throws t)
  let (v,t) ← value t
  guard (v = .null ∨ v = .undef)
  let (call,t) ← finish m true t
  return ((v,call),← endRaises t)

def compare : Parts := [.word "assert",.dot,.word "compareArray",.lp]

def expect : Reader Elements := fun t => do
  let (xs,t) ← array (← take [.comma] t)
  return (xs,← endAssertion t)

end Read
end JsProof.Test262.ArrayCopy
