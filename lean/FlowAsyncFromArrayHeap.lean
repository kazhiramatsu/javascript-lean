import FlowAsyncFromArrayClient

/-! A write publishes the resulting heap before the next read. The
destination length is set only on the terminal branch. Atomic writes
use the ordinary array operations from the iterator model. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FromArrayComposition
open AsyncIteratorCopy (Handler Item delivered success request plan)
open AsyncFromSync (Machine)
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
variable {S : Type}
open Objects Iteration
open IteratorCells (Memory)

structure Destination (S : Type) where
  heap : State S → Memory
  target : State S → Nat
  replace : State S → Memory → State S

variable (d : Destination S)

def finish (i : Nat) (k : State S → Memory → Plan S) : Plan S :=
  .read fun s =>
    fetch (ArrayFrom.arrayLength (d.heap s) (d.target s) i) fun
    | (.normal (),h) => k s h
    | _ => .blocked "length update refused"

theorem finish_eq (s : State S) (i : Nat) (k : State S → Memory → Plan S) :
    store (finish d i k) s = (do
      let (.normal (),h) ← ArrayFrom.arrayLength (d.heap s) (d.target s) i | none
      store (k s h) s) := by
  rw [finish,store_read]
  apply store_lookup; rintro ⟨ans,t⟩
  cases ans <;> rfl

def write (i : Nat) (x : Datum) (pull : Nat → Plan S) : Plan S :=
  .read fun s =>
    fetch (ArrayFrom.arrayDefine (d.heap s) (d.target s) i (.primitive x)) fun
    | (.normal (),h) => .write (d.replace s h) (pull (i+1))
    | _ => .blocked "element definition refused"

theorem write_eq (s : State S) (i : Nat) (x : Datum) (pull : Nat → Plan S)
    {next : State S → Nat → Option (State S)}
    (pull_eq : ∀ w n, store (pull n) w = next w n) :
    store (write d i x pull) s = (do
      let (.normal (),h) ← ArrayFrom.arrayDefine (d.heap s) (d.target s) i (.primitive x) | none
      next (d.replace s h) (i+1)) := by
  rw [write,store_read]
  apply store_lookup; rintro ⟨ans,h⟩
  cases ans with
  | normal => exact pull_eq _ _
  | _ => rfl

theorem after_write {s u : State S} {i : Nat} {x : Datum} {pull : Nat → Plan S}
    (run : Flow.Runs Flow.Linear.machine (write d i x pull) s () u) :
    ∃ h, ArrayFrom.arrayDefine (d.heap s) (d.target s) i (.primitive x) =
      some (.normal (),h) ∧
      Flow.Runs Flow.Linear.machine (pull (i+1)) (d.replace s h) () u := by
  rw [Flow.Linear.store_iff,write,store_read,store_fetch] at run
  obtain ⟨⟨out,h⟩,defined,rest⟩ := GeneratorMeta.unpack run
  cases out with
  | normal => exact ⟨h,defined,Flow.Linear.store_iff.mpr rest⟩
  | _ => cases rest

end JsProof.Test262.FromArrayComposition
