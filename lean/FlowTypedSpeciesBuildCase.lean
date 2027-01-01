import FlowTypedSpeciesAccessor
import Test262TypedSpeciesReject

/-! The gate constructor bodies either allocate an ordinary object or
return a typed view. An unsupported invocation has no execution. -/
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
variable {k : Element} {f : Factory} {le : Bool}
  {mem : Objects.DataViews.Bytes} {h t : Memory}

def report (kind : Product) : Code (Objects.Completion V) := .read fun s =>
  .write {s with extra := {s.extra with made := kind}} (.done (.normal (.object resultId)))

def place (obj : Object) : Code (Objects.Completion V) := .read fun s =>
  .write (s.setNode resultId obj) (report .ordinary)

def construct : Flow.TypedSpecies.Builder TypedSpecies.State Empty Empty := fun id args =>
  if id = 6 then fetch (Objects.Arrays.construct none args.values) place
  else if id = 7 then place {}
  else if id = 8 then report .empty
  else if id = customId then report .resized
  else .blocked "unknown species constructor"

theorem construct_eq (id : Nat) (args : Arguments) (s : Memory) :
    effect (construct id args) s = TypedSpecies.construct id args s := by
  rw [construct,TypedSpecies.construct,constructValues]
  by_cases a : id = 6
  · rw [ite_eq_left a,ite_eq_left a,Flow.Linear.lookup]
    cases Objects.Arrays.construct none args.values <;> rfl
  rw [ite_eq_right a,ite_eq_right a]
  by_cases b : id = 7
  · rw [ite_eq_left b,ite_eq_left b]; rfl
  rw [ite_eq_right b,ite_eq_right b]
  by_cases c : id = 8
  · rw [ite_eq_left c,ite_eq_left c]; rfl
  rw [ite_eq_right c,ite_eq_right c]
  by_cases d : id = customId
  · rw [ite_eq_left d,ite_eq_left d]; rfl
  rw [ite_eq_right d,ite_eq_right d]; rfl

theorem built (k : Element) : Flow.TypedSpecies.ImplementsBuilder machine (ops k) construct := by
  intro id args s answer u
  rw [Flow.Linear.runs_iff,construct_eq]
  rfl

def produce (w : Witness) (args : Arguments) : Code (Objects.Completion Witness) :=
  Flow.TypedSpecies.produce (ops w.view.element) fire construct w args

theorem produce_iff {w : Witness} {args : Arguments} {result : Objects.Completion Witness} :
    Flow.Runs machine (produce w args) h result t ↔
    Produced (ops w.view.element) w args h (result,t) := by
  rw [← Flow.VM.execution_iff]
  exact Flow.TypedSpecies.produced dispatches (built _)

end JsProof.Test262.TypedSpeciesComposition
