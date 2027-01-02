import JModelIteratorGateEnter
import ObjectIteratorEagerLaws

/-!
The eager helpers call with an undefined receiver. The callback’s post-state supplies both the continue path and IteratorClose. The original thrown value survives a throwing return method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.EagerPlan
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
variable {S : Type}
open Iteration.Eager (Cursor Event truth failure exhausted index)
open Assignment.Closing (returnKey)
open IteratorConversion (V)
variable {ops : Hooks S} {r : Record} {c : Cursor}
  {h t : Heap S} {i : ObjectId}

def unwind (ops : Hooks S) (r : Record) (prior : Iteration.Eager.Exit) :
    Code (Heap S) Event :=
  (IteratorReturn.close ops r.iterator prior).bind fun v => .done (.stop v)

theorem unwind_eq (ops : Hooks S) (r : Record) (prior : Iteration.Eager.Exit) (h : Heap S) :
    effect (unwind ops r prior) h = Iteration.Eager.unwind ops r h prior := by
  rw [unwind,sequence,IteratorReturn.close_eq,Iteration.Eager.unwind]
  rfl

def proceed (op : Iteration.Eager.Op) (i : Nat) : Code (Heap S) Event := .done (.more ⟨op,i+1⟩)

def answer (ops : Hooks S) (r : Record) (c : Cursor) (v w : V) : Code (Heap S) Event :=
  match c.op with
  | .every _ => if Properties.truthy w then proceed c.op c.index else unwind ops r (truth false)
  | .someTrue _ => if Properties.truthy w then unwind ops r (truth true) else proceed c.op c.index
  | .find _ => if Properties.truthy w then unwind ops r (.normal (.value v)) else proceed c.op c.index
  | .forEach _ => proceed c.op c.index
  | .reduce f (some _) => proceed (.reduce f (some w)) c.index
  | _ => .blocked "operation has no callback result"

theorem answer_eq (ops : Hooks S) (r : Record) (c : Cursor) (v w : V) (h : Heap S) :
    effect (answer ops r c v w) h = Iteration.Eager.answer ops r c v h w := by
  rw [answer,Iteration.Eager.answer]
  cases c.op with
  | reduce _ seed => cases seed <;> rfl
  | collect | forEach => rfl
  | _ => cases Properties.truthy w <;> first | rfl | exact unwind_eq _ _ _ _

def callback (ops : Hooks S) (r : Record) (c : Cursor) (v : V)
    (fn : ObjectId) (args : List V) : Code (Heap S) Event :=
  (emit (ops.call fn .undef args)).bind fun
    | .typeError => unwind ops r .typeError
    | .throwValue e => unwind ops r (.throwValue e)
    | .normal w => answer ops r c v w

theorem callback_eq (ops : Hooks S) (r : Record) (c : Cursor) (v : V)
    (fn : ObjectId) (args : List V) (h : Heap S) :
    effect (callback ops r c v fn args) h = Iteration.Eager.callback ops r c v h fn args := by
  rw [callback,sequence,emit_effect,Iteration.Eager.callback]
  cases ops.call fn .undef args h with
  | mk exit t => cases exit with
    | normal w => exact answer_eq ops r c v w t
    | _ => exact unwind_eq _ _ _ _

theorem failure_priority {fn args e read}
    (bad : ops.call fn .undef args h = (.throwValue e,t))
    (returned : Get ops.call t r.iterator returnKey (.object r.iterator) t.nodes.length read)
    (v : V) :
    Ends (callback ops r c v fn args) h (.stop (.throwValue e))
      (Assignment.Closing.invoke ops r.iterator read).2 :=
  Flow.Linear.trace_iff.mpr ((callback_eq _ _ _ _ _ _ _).trans
    (Iteration.Eager.callback_failure bad returned v))

end JsProof.JSCert.Registered.EagerPlan
