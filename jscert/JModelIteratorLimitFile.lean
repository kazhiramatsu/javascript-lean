import JModelIteratorLimitWatch
import FlowSeries

/-!
The file preserves the harness selection and the complete final heap for the class trials, all drop blocks and all take observations. A sequence can be split and resumed at any command boundary.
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

open Flow.Series (compile)

theorem list_eq {A : Type} (f : A → Code Memory Unit) (run : Memory → A → Option Memory)
    (one : ∀ x h, store (f x) h = run h x) (xs : List A) (h : Memory) :
    store (compile f xs) h = IteratorLimit.execute run h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    rw [compile,store_then,one,IteratorLimit.execute]
    exact continue_eq ih

theorem append {A : Type} {f : A → Code Memory Unit} {xs ys : List A} :
    Ends (compile f (xs ++ ys)) h () u ↔
      ∃ t, Ends (compile f xs) h () t ∧ Ends (compile f ys) t () u :=
  Flow.Series.trace_append

def plan : IteratorLimit.Program → Code Memory Unit
  | .watch n a b => watch n a b
  | .drop src ds => compile (blocks src) ds
  | .take src ts => compile (arrays src) ts

theorem plan_eq (p : IteratorLimit.Program) :
    store (plan p) initial = p.run := by
  cases p with
  | watch => exact watch_eq _ _ _
  | drop src ds => exact list_eq _ _ (blocks_eq src) ds _
  | take src ts => exact list_eq _ _ (arrays_eq src) ts _

theorem run_iff {p : IteratorLimit.Program} :
    Ends (plan p) initial () u ↔ IteratorLimit.Complete u p := by
  rw [relation,store_iff,plan_eq,IteratorLimit.run_iff]

def Complete (helpers : Bool) (p : IteratorLimit.Program) : Prop :=
  p.helper = helpers ∧ ∃ z, Ends (plan p) initial () z

theorem complete_iff {p : IteratorLimit.Program} {helpers : Bool} :
    Complete helpers p ↔ IteratorLimit.Passed helpers p :=
  and_congr Iff.rfl (exists_congr fun _ => run_iff)

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String}
    {helpers strict : Bool} :
    IteratorLimit.Pass helpers strict src ↔
    Accepted sys w IteratorLimit.lexAll IteratorLimit.parse strict src (Complete helpers) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl complete_iff.symm)

end JsProof.JSCert.Registered.IteratorLimits
