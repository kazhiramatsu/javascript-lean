import Test262IteratorBooleanMethods

/-!
The flat and flatMap branch covers exactly the zero-iteration
case of ECMA-262 (2025) §§23.1.3.13–14. Capture source length,
validate the mapper when present, and allocate before applying
the empty rule of FlattenIntoArray. A nonempty loop is unsupported.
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

def flatten (mapped b : Bool) : Option ResultValue := do
  let (.normal i,t) ← ArraySearch.toObject base initial (receiver b) | none
  let (.normal n,u) ← ArrayEdit.measure edit t i | none
  guard (!mapped || cb.callable u callback)
  let (.normal j,h) ← ArraySpecies.create species u i 0 | none
  guard (decide (ArraySearch.toLength n = 0))
  return (.normal (.object j),h)

structure Flat (mapped b : Bool) (out : ResultValue) : Prop where
  boxed : ArraySearch.toObject base initial (receiver b) = some (.normal 4,wrap b)
  measured : ArrayEdit.measure edit (wrap b) 4 = some (.normal (.natural 0),wrap b)
  callable : mapped = true → cb.callable (wrap b) callback = true
  speciesCreated : ArraySpecies.create species (wrap b) 4 0 = some (.normal 5,fresh b)
  noSteps : ¬ 0 < ArraySearch.toLength (.natural 0)
  result : out = (.normal (.object 5),fresh b)

theorem flattened (mapped b : Bool) : flatten mapped b = some (.normal (.object 5),fresh b) := by
  cases mapped <;> rfl

theorem flatten_iff {mapped b : Bool} {out : ResultValue} :
    flatten mapped b = some out ↔ Flat mapped b out := by
  rw [flattened]
  exact ⟨fun ok => ⟨(boxed b).1,rfl,fun _ => rfl,(new_array b).1,Nat.lt_irrefl 0,
    (Option.some.inj ok).symm⟩,fun done => congrArg some done.result.symm⟩

def Case.invoke (c : Case) : Option ResultValue :=
  match c.op with
  | .iter m => ArrayCallback.invoke cb initial (req m c.input c.seed) 0
  | .edit m => ArrayUpdate.invoke edit initial (cut m c.input) 2
  | .flatten mapped => flatten mapped c.input

def Executed (c : Case) (out : ResultValue) : Prop :=
  match c.op with
  | .iter m => ∃ t, ArrayCallback.Executes cb initial (req m c.input c.seed) t ∧
      t.events = [] ∧ (t.result,t.heap) = out
  | .edit m => ∃ n, ArrayUpdate.Executes edit initial (cut m c.input) out n ∧ n ≤ 2
  | .flatten mapped => Flat mapped c.input out

theorem invoked {c : Case} {out : ResultValue} :
    c.invoke = some out ↔ Executed c out := by
  rw [Case.invoke,Executed]
  cases c.op with
  | edit => exact ArrayUpdate.invoke_iff
  | flatten => exact flatten_iff
  | iter m =>
    rw [ArrayCallback.invoke_iff]
    constructor
    · rintro ⟨t,exec,bound,hit⟩
      exact ⟨t,exec,List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound),hit⟩
    · rintro ⟨t,exec,empty,hit⟩
      exact ⟨t,exec,by rw [empty];exact Nat.le_refl _,hit⟩
end JsProof.Test262.IteratorBoolean
