import JModelIteratorFromRecord
import JModelIteratorSuspendResume
import ObjectIteratorLazyLaws

/-!
A flatMap body rejects every primitive. Resolve the iterator method on the returned object, then capture next on the record obtained through the method or its fallback. An abrupt result closes the outer iterator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorLaziness
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.Helper (Cursor Closure Point Event Yielded action failure)
open Iteration (Move)
open IteratorReturn (close close_eq)
open IteratorConversion (V)
variable {S : Type} {f : Closure S} {c : Cursor} {p : Point} {h u : Heap S} {e : Event}

open IteratorConversion (get get_eq resolve capture object_eq capture_eq)

def record (ops : Hooks S) (sym : SymbolId) : V → Code (Heap S) (Objects.Completion Record)
  | .object i =>
    (get ops i (.symbol sym) (.object i)).bind fun exit =>
      (resolve ops (.object i) (some i) exit).bind (capture ops)
  | _ => .done .typeError

theorem record_eq (ops : Hooks S) (sym : SymbolId) (v : V) (h : Heap S) :
    effect (record ops sym v) h = Iteration.flattenable ops h sym v := by
  cases v with
  | object i =>
    rw [record,sequence,get_eq,Iteration.flattenable]
    apply continue_eq
    rintro ⟨exit,t⟩
    rw [sequence,object_eq]
    exact capture_eq ops _
  | _ => rfl

def unwind (f : Closure S) (c : Cursor) (pending : Iteration.Helper.Exit) : Code (Heap S) Event :=
  (close f.hooks f.outer.iterator pending).bind fun exit => .done (.endAt c exit)

theorem unwind_eq (f : Closure S) (c : Cursor) (pending : Iteration.Helper.Exit) (h : Heap S) :
    effect (unwind f c pending) h = Iteration.Helper.unwind f h c pending := by
  rw [unwind,sequence,close_eq,Iteration.Helper.unwind]
  rfl

def flatten (f : Closure S) (c : Cursor) (mapped : V) : Code (Heap S) Event :=
  (record f.hooks f.iterator mapped).bind fun
    | .normal r => .done (.more ⟨c,some r⟩)
    | .typeError => unwind f c .typeError
    | .throwValue e => unwind f c (.throwValue e)

theorem flatten_eq (f : Closure S) (c : Cursor) (mapped : V) (h : Heap S) :
    effect (flatten f c mapped) h = Iteration.Helper.flatten f h c mapped := by
  rw [flatten,sequence,record_eq,Iteration.Helper.flatten]
  apply continue_eq
  rintro ⟨exit,t⟩
  cases exit with
  | normal => rfl
  | _ => exact unwind_eq _ _ _ _

end JsProof.JSCert.Registered.IteratorLaziness
