import FlowTypedSpeciesAccessor
import Test262TypedSpeciesDefaultCreate

/-! A supplied species constructor can return an existing typed view.
Its invocation must match the selected identity and exact actual
arguments. Its heap transformation occurs before slot validation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesComposition
open TypedSpecies
open Objects (Heap Object Key Descriptor)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (Arguments Produced)
open TypedArrayFamily (Factory Features Visits visits_iff)
open TypedArrayIndex (Prepared)
open Flow.Linear (machine expansion effect fetch require)
open GeneratorMeta (V)
variable {a : TypedSpecies.Input} {k : Element} {f : Factory} {le : Bool}
  {mem : Objects.DataViews.Bytes} {h t : Memory}

def returning (ctor : Nat) (args : Arguments) (r : Witness) (change : Memory → Memory) :
    Flow.TypedSpecies.Builder TypedSpecies.State Empty Empty := fun id actual =>
  require (id = ctor ∧ actual = args) <|
    .read fun s => .write (change s) (.done (.normal (.object r.id)))

theorem returning_ok (ctor : Nat) (args : Arguments) (r : Witness) (change : Memory → Memory) :
    Flow.TypedSpecies.ImplementsBuilder machine
      (TypedSpeciesDefault.returned ctor args r change) (returning ctor args r change) := by
  intro id actual s result t
  rw [returning,Flow.Linear.require_iff,Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff]
  change _ ↔ (if id = ctor ∧ actual = args then some (.normal (.object r.id),change s)
    else none) = some (result,t)
  by_cases hit : id = ctor ∧ actual = args
  · rw [ite_eq_left hit,Option.some.injEq,Prod.mk.injEq]
    exact ⟨And.right,fun ok => ⟨hit,ok⟩⟩
  · rw [ite_eq_right hit]
    exact ⟨fun no => False.elim (hit no.1),fun bad => (by cases bad)⟩

def allocate (ctor : Nat) (args : Arguments) (r : Witness) (change : Memory → Memory)
    (src : Witness) : Code (Objects.Completion Witness) :=
  Flow.TypedSpecies.produce (TypedSpeciesDefault.returned ctor args r change) fire
    (returning ctor args r change) src args

theorem allocate_iff {ctor : Nat} {args : Arguments} {src dst : Witness} {change : Memory → Memory}
    {result : Objects.Completion Witness} :
    Flow.Runs machine (allocate ctor args dst change src) h result t ↔
      Produced (TypedSpeciesDefault.returned ctor args dst change) src args h (result,t) := by
  rw [← Flow.VM.execution_iff]
  exact Flow.TypedSpecies.produced dispatches (returning_ok _ _ _ _)

end JsProof.Test262.TypedSpeciesComposition
