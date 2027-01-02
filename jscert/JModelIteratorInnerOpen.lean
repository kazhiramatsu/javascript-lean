import JModelIteratorActionsRequest
import JModelIteratorConcatBatch
import Test262IteratorInner

/-!
A new mapper closes over its supplied actions. Allocate it only after obtaining the outer generator, then select the flatMap method on that generator. A repeated source uses the same receiver and counter during collection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorFlat
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorBox.Driver (Actions core driver byRequest property)
open IteratorStream (Source)
open IteratorPlan (Method staticRead)
open IteratorFrom (initial func)
open Iteration.Helper (Request)
open GeneratorMeta (V key)
open Keyed.Constructor (nextKey valueKey doneKey)
open Values (Datum Number)
variable {a : Actions} {i j : ObjectId} {h u : Memory} {r : Record}
open IteratorInner (Mapper KeyName extend mapActions delegated capture)
open ConcatPlan (pack)
open IteratorCollect (compare compare_eq)

def start (a : Actions) (f : Mapper) (outer : ObjectId) : Code Memory (Actions × ObjectId) :=
  (emit (fun h : Memory => h.allocate func)).bind fun id =>
    let methods := extend (mapActions id f) a
    (IteratorBoxing.start methods outer id).bind fun helper => .done (methods,helper)

theorem start_eq (a : Actions) (f : Mapper) (outer : ObjectId) (h : Memory) :
    effect (start a f outer) h = (IteratorInner.start a f h outer).map pack := by
  rw [start,sequence,emit_effect,IteratorInner.start]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,IteratorBoxing.start_eq]
  apply ConcatPlan.bind_map
  rintro ⟨i,t⟩
  rfl

def generated (a : Actions) (f : Mapper) (g : Source) : Code Memory (Actions × ObjectId) :=
  (FromClient.instantiate g).bind fun
    | .object i => start a f i
    | _ => .blocked "expected an outer iterator"

theorem generated_eq (a : Actions) (f : Mapper) (g : Source) (h : Memory) :
    effect (generated a f g) h = (IteratorInner.generated a f h g).map pack := by
  rw [generated,sequence,FromClient.instantiate_eq,IteratorInner.generated]
  apply ConcatPlan.bind_map
  rintro ⟨v,t⟩
  cases v with
  | object => exact start_eq _ _ _ _
  | _ => rfl

theorem handoff {A B : Type} (p : Code Memory (A × B)) (h : Memory)
    {result : Option (A × B × Memory)} (same : effect p h = result.map pack)
    (k : A → B → Code Memory Unit) :
    store (p.bind fun (a,b) => k a b) h =
      (result >>= fun (a,b,t) => store (k a b) t) := by
  rw [store_bind,same]
  cases result with
  | none => rfl
  | some hit => obtain ⟨a,b,t⟩ := hit; rfl

def copies (array : Bool) (i : Number) : Mapper := fun h v _ => do
  let .primitive (.number n) := v | none
  IteratorInner.repeated h array i n

def repeated (g : Source) (array : Bool) (i : Number) (xs : List Datum) : Code Memory Unit :=
  (generated IteratorInner.repeatMethods (copies array i) g).bind fun (a,j) =>
    compare a j (.object j) (xs.map Objects.Value.primitive)

theorem repeated_eq (g : Source) (array : Bool) (i : Number) (xs : List Datum) :
    store (repeated g array i xs) initial = IteratorInner.repeatRun g array i xs := by
  rw [repeated,IteratorInner.repeatRun]
  refine (handoff _ _ (generated_eq _ _ _ _) (fun a j =>
    compare a j (.object j) (xs.map Objects.Value.primitive))).trans ?_
  apply continue_eq
  rintro ⟨a,j,t⟩
  exact compare_eq _ _ _ _ _

end JsProof.JSCert.Registered.IteratorFlat
