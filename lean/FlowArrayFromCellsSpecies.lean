import FlowArrayFromCellsTarget
import FlowClassSpeciesCreate

/-! A subsequent Array.prototype.map tests the actual destination
roster and looks up constructor and @@species before allocating. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCellsComposition
open Flow.Linear (Code effect machine fetch insist require sequence isolate)
open Flow (Runs)
open Objects (ObjectId Key Calls)
open Values (Datum)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)
open IteratorCells
open GeneratorMeta (V key)
variable {p : IteratorCells.Program} {h t : Memory} {out : IteratorCells.End}
  {i j n : Nat} {v : Datum} {ys : Elements}

def brand (i : ObjectId) : Code Memory (Objects.Completion Bool) :=
  .read fun h => insist (h.extra.destinations.contains i) (.done (.normal true))

def methods : Flow.SpeciesChoice.Methods State Empty Empty where
  isArray := brand
  get i k := Flow.TypedSequence.get (hooks invoke) i
    (if k = Objects.ArraySpecies.speciesKey then speciesKey else k)
  fresh n := fresh (some n)
  construct i n := allocate (.object i) (some n)

theorem methods_ok : Flow.SpeciesChoice.Models machine methods species where
  isArray i := by
    intro h a t
    rw [Flow.Linear.runs_iff]
    dsimp only [methods,brand,effect,species]
    cases h.extra.destinations.contains i <;> rfl
  get i k := by
    intro h a t
    rw [Flow.Linear.runs_iff,methods,Flow.TypedSequence.get_effect]
    rfl
  fresh n := by
    intro h a t
    rw [Flow.Linear.runs_iff,methods,fresh_effect]; rfl
  construct i n := by
    intro h a t
    rw [Flow.Linear.runs_iff,methods,allocate_effect]; rfl

def speciesCreate := Flow.SpeciesChoice.create methods species

theorem created_iff {result : Objects.Completion ObjectId} :
    Runs machine (speciesCreate i n) h result t ↔
      Objects.ArraySpecies.Creates species h i n (result,t) :=
  (Flow.SpeciesChoice.create_iff methods_ok i n).trans Objects.ArraySpecies.create_iff

end JsProof.Test262.IteratorCellsComposition
