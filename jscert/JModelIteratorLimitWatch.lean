import JModelIteratorLimitClass

/-!
The two class trials use the same constructor and next method. Each trial sees its own valueGets array. Replacing the array leaves all preceding effects in the heap.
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

open IteratorLimit (newLog log recorded effects)
open IteratorTrace (setLocal)

def reset : Code Memory Unit :=
  (emit (fun h : Memory => h.allocate IteratorStream.fresh)).bind fun i =>
    .read fun t => .write (setLocal t "valueGets" true (.object i)) (.done ())

theorem reset_eq (h : Memory) : store reset h = some (newLog h) := rfl

def trial (cls fn : ObjectId) (n : Number) (w : Watch) : Code Memory Unit :=
  (instantiate cls n w.length).bind fun i =>
    (start false (effects fn) i (.plain w.limit)).bind fun j =>
      .read fun u => fetch (recorded u w.before) fun _ =>
        (check (effects fn) j w.value w.done).bind fun _ =>
          .read fun z => insist (decide (log z = some (w.after.map Objects.Value.primitive))) (.done ())

theorem trial_eq (cls fn : ObjectId) (n : Number) (w : Watch) (h : Memory) :
    store (trial cls fn n w) h = IteratorLimit.trial cls fn n h w := by
  rw [trial,store_bind,instantiate_eq,IteratorLimit.trial]
  apply continue_eq
  rintro ⟨i,t⟩
  rw [store_bind,start_eq]
  apply continue_eq
  rintro ⟨j,u⟩
  rw [store_read,store_fetch]
  apply continue_eq
  rintro ⟨⟩
  rw [store_then,check_eq]
  apply continue_eq
  intro z
  rw [store_read,store_test]
  rfl

theorem trial_iff {cls fn : ObjectId} {n : Number} {w : Watch} :
    Ends (trial cls fn n w) h () u ↔ IteratorLimit.Trial cls fn n h w u := by
  rw [relation,store_iff,trial_eq,IteratorLimit.trial_iff]

def watch (n : Number) (first second : Watch) : Code Memory Unit :=
  reset.bind fun _ => declare.bind fun (cls,fn) =>
    (trial cls fn n first).bind fun _ =>
      reset.bind fun _ => trial cls fn n second

theorem watch_eq (n : Number) (first second : Watch) :
    store (watch n first second) initial = (IteratorLimit.Program.watch n first second).run := by
  rw [watch,store_then,reset_eq,IteratorLimit.Program.run]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [store_bind,declare_eq]
  cases IteratorLimit.declare (newLog initial) with
  | none => rfl
  | some triple =>
    obtain ⟨cls,fn,t⟩ := triple
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,pack]
    rw [store_then,trial_eq]
    apply continue_eq
    intro u
    rw [store_then,reset_eq]
    exact trial_eq _ _ _ _ _

end JsProof.JSCert.Registered.IteratorLimits
