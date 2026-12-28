import Test262IteratorMutate

/-!
An entire pair of assertion statements using a Boolean primitive
receiver and an optional empty arrow. Keep every argument and parse
the expected value separately. An arrow after a LineTerminator is
invalid even when its body cannot run.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBoolean
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open Assign (lengthKey)
open KeyedTable.Read (Reader take word datum)
open IteratorCopy.Read (endAssertion)
open IteratorCells (Memory State)
open IteratorCells.Read (value)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorCells.lexAll

inductive Method where
  | iter (m : ArrayCallback.Method)
  | edit (m : ArrayEdit.Method)
  | flatten (map : Bool)
  deriving DecidableEq, Repr, Lean.ToExpr

def Method.takesCallback : Method → Bool
  | .iter .. => true
  | .flatten b => b
  | .edit .. => false

def Method.fold : Method → Bool
  | .iter m => m.folds
  | _ => false

inductive Answer where
  | same (v : Datum)
  | empty
  deriving Repr, Lean.ToExpr

structure Case where
  op : Method
  input : Bool
  seed : Option Datum
  result : Answer
  deriving Repr, Lean.ToExpr

def Case.helper (c : Case) :=
  match c.result with
  | .same _ => false
  | .empty => true

structure Program where
  first : Case
  last : Case
  deriving Repr, Lean.ToExpr

def Program.helper (p : Program) := p.first.helper || p.last.helper

namespace Read

def method : String → Option Method
  | "every" => some (.iter .every)
  | "some" => some (.iter .someOf)
  | "forEach" => some (.iter .forEach)
  | "filter" => some (.iter .filter)
  | "map" => some (.iter .map)
  | "find" => some (.iter .find)
  | "findIndex" => some (.iter .findIndex)
  | "findLast" => some (.iter .findLast)
  | "findLastIndex" => some (.iter .findLastIndex)
  | "reduce" => some (.iter .reduce)
  | "reduceRight" => some (.iter .reduceRight)
  | "slice" => some (.edit .slice)
  | "splice" => some (.edit .splice)
  | "flat" => some (.flatten false)
  | "flatMap" => some (.flatten true)
  | _ => none

def arrow (t : Tokens) : Option Tokens := do
  let ⟨.word "=>",_,false⟩::t ← take [.comma,.lp,.rp] t | none
  take [.lc,.rc] t

def args (m : Method) : Reader (Option Datum) := fun t => do
  let t ← if m.takesCallback then arrow t else some t
  if m.fold then
    let (seed,t) ← value (← take [.comma] t)
    return (some seed,t)
  return (none,t)

def answer (method : String) : Reader Answer := fun t => do
  if method = "compareArray" then return (.empty,← take [.lb,.rb] t)
  guard (method = "sameValue")
  let (x,t) ← value t
  return (.same x,t)

def statement : Reader Case := fun t => do
  let (test,t) ← word (← take [.word "assert",.dot] t)
  let (name,t) ← word (← take [.lp,.word "Array",.dot,.word "prototype",.dot] t)
  let m ← method name
  let (.flag b,t) ← datum (← take [.dot,.word "call",.lp] t) | none
  let (init,t) ← args m t
  let (expected,t) ← answer test (← take [.rp,.comma] t)
  return (⟨m,b,init,expected⟩,← endAssertion t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← Read.statement ts
  let (b,[]) ← Read.statement t | none
  return ⟨a,b⟩
end JsProof.Test262.IteratorBoolean
