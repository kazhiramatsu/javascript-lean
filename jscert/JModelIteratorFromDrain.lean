import JModelIteratorFromCollect
import JModelIteratorEagerRun

/-!
The eager path captures next directly. Its return value is materialized as a fresh array only after all requests succeeded, including the final check of the iterator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.FromClient
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.From (Config Handle)
open Iteration.Helper (Request)
open GeneratorMeta (V key flag)
open IteratorTrace (Memory Cell data root setLocal localValue)
open IteratorPlan (Method staticRead iterProto iterCtor)
open IteratorShape (ordinary fromId functionProto)
open IteratorStream (Source)
open IteratorFrom (initial cfg hooks slot property fn onResult)
open Keyed.Constructor (nextKey valueKey doneKey)

def finishArray (xs : List V) : Code Memory Unit :=
  (emit (fun h => IteratorTrace.array h (xs.map some))).bind fun
    | .normal (.object _) => .done ()
    | _ => .blocked "array allocation failed"

theorem finish_eq (xs : List V) (h : Memory) :
    store (finishArray xs) h = (do
      let (.normal (.object _),u) := IteratorTrace.array h (xs.map some) | none
      return u) := by
  rw [finishArray,store_bind,emit_effect]
  cases IteratorTrace.array h (xs.map some) with
  | mk r u => cases r with
    | normal v => cases v <;> rfl
    | _ => rfl

def drain (ops : Hooks Cell) (i : ObjectId) (budget : Nat) : Code Memory Unit :=
  (Flow.TypedSequence.capture ops i).bind fun
    | .normal r => (EagerPlan.drive ops r budget ⟨.collect [],0⟩).bind fun
      | .normal (.items xs) => .read fun z => insist (!(data z).invalid) (finishArray xs)
      | _ => .blocked "toArray did not complete with a list"
    | _ => .blocked "could not obtain an iterator record"

theorem drain_eq (ops : Hooks Cell) (i : ObjectId) (budget : Nat) (h : Memory) :
    store (drain ops i budget) h = (do
      let (.normal r,t) ← Iteration.direct ops h i | none
      let (.normal (.items xs),z) ← Iteration.Eager.drive ops r t ⟨.collect [],0⟩ budget | none
      guard (!(data z).invalid)
      store (finishArray xs) z) := by
  rw [drain,store_bind,Flow.TypedSequence.capture_effect]
  apply continue_eq
  rintro ⟨a,t⟩
  cases a with
  | normal r =>
    dsimp only
    rw [store_bind,EagerPlan.drive_eq]
    apply continue_eq
    rintro ⟨res,z⟩
    cases res with
    | normal answer =>
      cases answer with
      | items xs =>
        dsimp only
        rw [store_read,store_test]
      | _ => rfl
    | _ => rfl
  | _ => rfl

def toArray (env : IteratorFrom.Env) (w : Handle) : Code Memory Unit :=
  .read fun h =>
    let m := Method.toArray
    insist (decide (staticRead h w.id (key m.label) = some (.object m.id))) <|
      drain (onResult env w) w.id 24

theorem to_array_eq (env : IteratorFrom.Env) (w : Handle) (h : Memory) :
    store (toArray env w) h = IteratorFrom.toArray env h w := by
  rw [toArray,store_read,store_test,drain_eq,IteratorFrom.toArray]
  apply continue_eq
  intro _
  apply continue_eq
  rintro ⟨a,t⟩
  cases a with
  | normal r =>
    apply continue_eq
    rintro ⟨res,z⟩
    cases res with
    | normal answer =>
      cases answer with
      | items xs =>
        apply continue_eq
        intro _
        exact finish_eq _ _
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem drained {env : IteratorFrom.Env} {w : Handle} {h u : Memory}
    (ran : Ends (toArray env w) h () u) :
    ∃ r t xs z id, Iteration.Captured (onResult env w) h w.id (.normal r,t) ∧
      Ends (EagerPlan.drive (onResult env w) r 24 ⟨.collect [],0⟩) t (.normal (.items xs)) z ∧
      IteratorTrace.array z (xs.map some) = (.normal (.object id),u) := by
  rw [relation,store_iff,to_array_eq] at ran
  obtain ⟨r,t,n,xs,z,id,opened,budget,steps,alloc⟩ := IteratorFrom.collected ran
  exact ⟨r,t,xs,z,id,opened,EagerPlan.drive_iff.mpr ⟨n,budget,steps⟩,alloc⟩

end JsProof.JSCert.Registered.FromClient
