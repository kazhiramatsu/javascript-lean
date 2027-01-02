import JModelIteratorFromDispatch

/-!
Array.from reads the iteration method before allocating its target. It then obtains a fresh record and writes elements from index zero using the result callbacks.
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

def iterated (base : IteratorStream.Env) (i f : ObjectId) : Code Memory Record :=
  (emit (IteratorStream.call base f (.object i) [])).bind fun
    | .normal (.object it) => (Flow.TypedSequence.capture (IteratorStream.ops base) it).bind fun
      | .normal r => .done r
      | _ => .blocked "failed to capture next"
    | _ => .blocked "expected an iterator object"

theorem iterated_eq (base : IteratorStream.Env) (i f : ObjectId) (h : Memory) :
    effect (iterated base i f) h = IteratorStream.iterated base h i f := by
  rw [iterated,sequence,emit_effect,IteratorStream.iterated]
  cases IteratorStream.call base f (.object i) [] h with
  | mk r t =>
    cases r with
    | normal v =>
      cases v with
      | object it =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [sequence,Flow.TypedSequence.capture_effect]
        apply continue_eq
        rintro ⟨result,u⟩
        cases result <;> rfl
      | _ => rfl
    | _ => rfl

def arrayFrom (env : IteratorFrom.Env) (w : Handle) : Code Memory ObjectId :=
  .read fun h =>
    fetch (IteratorStream.methodId ordinary h w.id) fun f =>
      (emit (fun u : Memory => u.allocate IteratorStream.fresh)).bind fun id =>
        (iterated ordinary w.id f).bind fun r =>
          (IteratorCollect.fill (onResult env w) r id 24 0).bind fun _ =>
            .read fun z => insist (!(data z).invalid) (.done id)

theorem array_eq (env : IteratorFrom.Env) (w : Handle) (h : Memory) :
    effect (arrayFrom env w) h = IteratorFrom.arrayFrom env h w := by
  rw [arrayFrom,effect,Flow.Linear.lookup,IteratorFrom.arrayFrom]
  apply continue_eq
  intro f
  rw [sequence,emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [sequence,iterated_eq]
  apply continue_eq
  rintro ⟨r,u⟩
  rw [Flow.Linear.resume,IteratorCollect.fill_eq]
  apply continue_eq
  intro z
  rw [effect,Flow.Linear.test]
  rfl

theorem array_iff {env : IteratorFrom.Env} {w : Handle} {h z : Memory} {id : ObjectId} :
    Ends (arrayFrom env w) h id z ↔ IteratorFrom.BuiltArray env h w id z := by
  rw [relation,Flow.Linear.runs_iff,array_eq,IteratorFrom.arrayFrom_iff]

def compare (env : IteratorFrom.Env) (w : Handle) (xs : List Values.Datum) : Code Memory Unit :=
  (arrayFrom env w).bind fun i => .read fun z =>
    insist (decide (IteratorStream.readArray z i = some (xs.map Objects.Value.primitive))) (.done ())

theorem compare_eq (env : IteratorFrom.Env) (w : Handle) (xs : List Values.Datum) (h : Memory) :
    store (compare env w xs) h = IteratorFrom.compare env h w xs := by
  rw [compare,store_bind,array_eq,IteratorFrom.compare]
  apply continue_eq
  rintro ⟨i,z⟩
  rw [store_read,store_test]
  rfl

theorem callback {env : IteratorFrom.Env} {w : Handle} {self : V} {args : List V} {h : Memory}
    (valid : (data ((onResult env w).call IteratorFrom.nextFn self args h).2).invalid = false) :
    let r := (onResult env w).call IteratorFrom.nextFn self args h
    Ends (method env w self .next args) h r.1 r.2 :=
  IteratorWrapper.invoke_iff.mpr (IteratorFrom.wrapped_step valid)

end JsProof.JSCert.Registered.FromClient
