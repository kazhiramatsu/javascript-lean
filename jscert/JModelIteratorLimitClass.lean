import JModelIteratorLimitCheck
import JModelIteratorFromHeritage
import JModelIteratorPropertyAccess

/-!
Class setup selects Iterator as the heritage, installs the next function and creates a fresh receiver from its constructor prototype. The count and length stores are ordinary assignments and may stop independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorLimits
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
open IteratorFrom (func)
open Iteration.Helper (Request)
open GeneratorMeta (V key)
open Keyed.Constructor (nextKey valueKey doneKey)
open Values (Datum Number)
variable {a : Actions} {i j : ObjectId} {h u : Memory} {r : Record}
open IteratorLimit (Count Drop Watch mode op context initial inherited)
open IteratorBoxing (helper)
open IteratorInner (extend)
open ConcatPlan (pack)

open IteratorProperty (assign assign_eq)
open IteratorLimit (noCalls)
open IteratorPlan (hidden iterCtor)

def declare : Code Memory (ObjectId × ObjectId) :=
  FromClient.derive.bind fun cls => .read fun t =>
    fetch (IteratorShape.readPrototype t cls) fun p =>
      fetch (t.node p) fun proto =>
        (emit (fun h : Memory => h.allocate func)).bind fun fn => .read fun u =>
          .write (u.setNode p (proto.put nextKey (hidden fn))) (.done (cls,fn))

theorem declare_eq (h : Memory) :
    effect declare h = (IteratorLimit.declare h).map pack := by
  rw [declare,sequence,FromClient.derive_eq,IteratorLimit.declare]
  apply ConcatPlan.bind_map
  rintro ⟨cls,t⟩
  rw [effect,Flow.Linear.lookup]
  apply ConcatPlan.bind_map
  intro p
  rw [Flow.Linear.lookup]
  apply ConcatPlan.bind_map
  intro parent
  rfl

def construct (cls : ObjectId) : Code Memory (Objects.Completion V) :=
  if cls = iterCtor then .done .typeError
  else .read fun h => fetch (IteratorShape.readPrototype h cls) fun p =>
    (emit (fun t : Memory => t.allocate {prototype := some p})).bind fun i =>
      .done (.normal (.object i))

theorem construct_eq (cls : ObjectId) (h : Memory) :
    effect (construct cls) h = IteratorShape.construct h (some cls) := by
  rw [construct,IteratorShape.construct]
  split
  · rfl
  · rw [effect,Flow.Linear.lookup]; rfl

def storeNumber (i : ObjectId) (k : Key) (n : Number) : Code Memory Unit :=
  (assign noCalls i k (.primitive (.number n))).bind fun
    | .normal true => .read fun t => insist (!(data t).invalid) (.done ())
    | _ => .blocked "expected a successful numeric property write"

theorem store_eq (i : ObjectId) (k : Key) (n : Number) (h : Memory) :
    store (storeNumber i k n) h = IteratorLimit.storeNumber h i k n := by
  rw [storeNumber,store_bind,assign_eq,IteratorLimit.storeNumber]
  apply continue_eq
  rintro ⟨exit,t⟩
  cases exit with
  | normal b =>
    cases b with
    | true => dsimp only; rw [store_read,store_test]; rfl
    | false => rfl
  | _ => rfl

def instantiate (cls : ObjectId) (n len : Number) : Code Memory ObjectId :=
  (construct cls).bind fun
    | .normal (.object i) =>
      (storeNumber i (key "count") n).bind fun _ =>
        (storeNumber i Assign.lengthKey len).bind fun _ => .done i
    | _ => .blocked "expected a fresh Iterator receiver"

theorem instantiate_eq (cls : ObjectId) (n len : Number) (h : Memory) :
    effect (instantiate cls n len) h = IteratorLimit.instantiate h cls n len := by
  rw [instantiate,sequence,construct_eq,IteratorLimit.instantiate]
  apply continue_eq
  rintro ⟨exit,t⟩
  cases exit with
  | normal v =>
    cases v with
    | object i =>
      dsimp only
      rw [Flow.Linear.resume,store_eq]
      apply continue_eq
      intro b
      rw [Flow.Linear.resume,store_eq]
      rfl
    | _ => rfl
  | _ => rfl

end JsProof.JSCert.Registered.IteratorLimits
