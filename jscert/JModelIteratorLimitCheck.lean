import JModelIteratorLimitEnter

/-!
Advancing a limit helper uses the saved frame in the current heap, including an outer helper if one was composed. Only a normal object result with the observed value and done fields is accepted.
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

open IteratorActions (actual actual_eq)

def check (a : Actions) (i : ObjectId) (value done : Datum) : Code Memory Unit :=
  .read fun h =>
    insist (decide (staticRead h i nextKey = some (.object IteratorTrace.nextFn))) <|
      (IteratorFrames.dispatch (driver a) i .next).bind fun
        | .normal (.object j) =>
          .read fun t => insist (!(data t).invalid) (actual j value done)
        | _ => .blocked "expected a next result"

theorem check_eq (a : Actions) (i : ObjectId) (value done : Datum) (h : Memory) :
    store (check a i value done) h = IteratorLimit.check a h i value done := by
  rw [check,store_read,store_test,IteratorLimit.check]
  apply continue_eq
  rintro ⟨⟩
  rw [store_bind,IteratorFrames.dispatch_eq]
  apply continue_eq
  rintro ⟨exit,t⟩
  cases exit with
  | normal v =>
    cases v with
    | object id =>
      dsimp only
      rw [store_read,store_test]
      apply continue_eq
      rintro ⟨⟩
      exact actual_eq _ _ _ _
    | _ => rfl
  | _ => rfl

theorem observed {value done : Datum} (ran : Ends (check a i value done) h () u) :
    (∀ call, Get call h i nextKey (.object i) h.nodes.length (.normal (.object IteratorTrace.nextFn),h)) ∧
      ∃ id, Ends (IteratorFrames.dispatch (driver a) i .next) h (.normal (.object id)) u ∧
        (data u).invalid = false ∧ staticRead u id valueKey = some (.primitive value) ∧
        staticRead u id doneKey = some (.primitive done) := by
  rw [relation,store_iff,check_eq] at ran
  obtain ⟨read,id,dispatch,rest⟩ := IteratorLimit.observed ran
  exact ⟨read,id,IteratorFrames.dispatch_iff.mpr dispatch,rest⟩

def further (j : ObjectId) : Option Count → Code Memory ObjectId
  | none => .done j
  | some k => start false inherited j k

def blocks (src : Source) (d : Drop) : Code Memory Unit :=
  (FromClient.instantiate src).bind fun
    | .object i =>
      (start false inherited i d.first).bind fun j =>
        (further j d.second).bind fun k => check inherited k d.value d.done
    | _ => .blocked "expected an iterator for drop"

theorem blocks_eq (src : Source) (d : Drop) (h : Memory) :
    store (blocks src d) h = IteratorLimit.blocks src h d := by
  rw [blocks,store_bind,FromClient.instantiate_eq,IteratorLimit.blocks]
  apply continue_eq
  rintro ⟨v,t⟩
  cases v with
  | object id =>
    dsimp only
    rw [store_bind,start_eq]
    apply continue_eq
    rintro ⟨j,u⟩
    rw [store_bind]
    cases d.second with
    | none => exact check_eq _ _ _ _ _
    | some n =>
      dsimp only
      rw [further,start_eq]
      apply continue_eq
      rintro ⟨k,b⟩
      exact check_eq _ _ _ _ _
  | _ => rfl

def arrays (src : Source) (obs : Count × List Datum) : Code Memory Unit :=
  (FromClient.instantiate src).bind fun
    | .object i =>
      (start true inherited i obs.1).bind fun j =>
        IteratorCollect.compare inherited j (.object j) (obs.2.map Objects.Value.primitive)
    | _ => .blocked "expected an iterator for take"

theorem arrays_eq (src : Source) (obs : Count × List Datum) (h : Memory) :
    store (arrays src obs) h = IteratorLimit.arrays src h obs := by
  rw [arrays,store_bind,FromClient.instantiate_eq,IteratorLimit.arrays]
  apply continue_eq
  rintro ⟨v,t⟩
  cases v with
  | object id =>
    dsimp only
    rw [store_bind,start_eq]
    apply continue_eq
    rintro ⟨j,u⟩
    exact IteratorCollect.compare_eq _ _ _ _ _
  | _ => rfl

end JsProof.JSCert.Registered.IteratorLimits
