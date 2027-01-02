import JModelIteratorActionsReduce

/-!
The same file judgment covers both harness choices. Its execution starts at the Iterator.from realm and identifies precisely the final heap of the original counter program.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorActions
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

def plan : IteratorCounter.Program → Code Memory Unit
  | .filter test => filter test
  | .effects g xs => effects g xs
  | .reduce xs n => reduce xs n

theorem plan_eq (p : IteratorCounter.Program) :
    store (plan p) initial = p.run := by
  cases p with
  | filter => exact filter_eq _
  | effects => exact effects_eq _ _
  | reduce => exact reduce_eq _ _

theorem run_iff {p : IteratorCounter.Program} :
    Ends (plan p) initial () u ↔ IteratorCounter.Complete u p := by
  rw [relation,store_iff,plan_eq,IteratorCounter.run_iff]

def Complete (helpers : Bool) (p : IteratorCounter.Program) : Prop :=
  p.helper = helpers ∧ ∃ z, Ends (plan p) initial () z

theorem complete_iff {p : IteratorCounter.Program} {helpers : Bool} :
    Complete helpers p ↔ IteratorCounter.Passed helpers p :=
  and_congr Iff.rfl (exists_congr fun _ => run_iff)

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String}
    {helpers strict : Bool} :
    IteratorCounter.Pass helpers strict src ↔
    Accepted sys w IteratorCounter.lexAll IteratorCounter.parse strict src (Complete helpers) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl complete_iff.symm)

end JsProof.JSCert.Registered.IteratorActions
