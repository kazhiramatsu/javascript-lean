import Test262ArrayFlatSteps

/-!
Source certificates for flat and flatMap. Comparison helpers and strict-only
callbacks are separate. Empty or unobserved programs do not pass.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlat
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

open Compound.ArithmeticNumber (sum product)

def Step.arrayComparison : Step → Bool
  | .compare .. => true
  | _ => false

def Step.observation : Step → Bool
  | .throws .. | .same .. | .compare .. => true
  | _ => false

def Flavor.permit (mode : Flavor) := decide (mode = .strict)

def Program.admissible (f : Flavor) (p : Program) :=
  decide (p.steps.any Step.arrayComparison = decide (f ≠ .bare)) &&
    p.steps.any Step.observation

def verify (f : Flavor) (p : Program) :=
  p.admissible f && (execute p.argumentsAlias f.permit initial p.steps).isSome

def Passed (f : Flavor) (p : Program) :=
  p.admissible f = true ∧ ∃ z, Executes p.argumentsAlias f.permit initial p.steps z

variable {f : Flavor} {p : Program}

theorem sound (ok : verify f p = true) : Passed f p := by
  obtain ⟨admit,hit⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨admit,?_⟩
  cases ev : execute p.argumentsAlias f.permit initial p.steps with
  | none => rw [ev] at hit;cases hit
  | some z => exact ⟨z,complete ev⟩

def Pass (f : Flavor) (strict : Bool) (effective : String) : Prop :=
  (f = .strict → strict = true) ∧
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed f p

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify f p = true) (ordinary : f ≠ .strict) (mode : Bool) :
    Pass f mode (script mode src) :=
  ⟨fun h => (ordinary h).elim,ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩

theorem passStrict {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify .strict p = true) : Pass .strict true (script true src) :=
  ⟨fun _ => rfl,ts,p,lexedWith lexAll bind comment lex true,parsed,sound ok⟩
end JsProof.Test262.ArrayFlat
