import JModelIteratorFromSnapshots
import JModelIteratorFromHeritage
import JModelIteratorFromArity
import JModelIteratorFromThrough
import JModelIteratorConcatBatch

/-!
The script chooses a VM sequence, retaining helper selection and carrying one heap across all assertions. Batch append specifies the state handed from a prefix to a suffix.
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

open ConcatClient (each each_eq)

def scriptCode : IteratorFrom.Program → Code Memory Unit
  | .callable g v => callableScript g v
  | .convert xs => each conversion xs
  | .compare xs => each comparison xs
  | .count c => counted c
  | .throwing => throwing
  | .returns x => returns x
  | .inherits x g => inherits x g
  | .forwards g xs => forwards g xs
  | .arity x y => arity x y
  | .through q => through q
  | .fallback g tests => each (fallback g) tests

theorem code_eq (p : IteratorFrom.Program) : store (scriptCode p) initial = p.run := by
  cases p with
  | callable => exact callable_eq _ _
  | convert => exact each_eq (fun x h => conversion_eq h x) _ _
  | compare => exact each_eq (fun x h => comparison_eq h x) _ _
  | count => exact counted_eq _
  | throwing => exact throwing_eq
  | returns => exact returns_eq _
  | inherits => exact inherits_eq _ _
  | forwards => exact forwards_eq _ _
  | arity => exact arity_eq _ _
  | through => exact through_eq _
  | fallback => exact each_eq (fallback_eq _) _ _

theorem compare_append {xs ys : List IteratorFrom.Comparison} {h t : Memory} :
    Ends (scriptCode (.compare (xs ++ ys))) h () t ↔
      ∃ u, Ends (scriptCode (.compare xs)) h () u ∧ Ends (scriptCode (.compare ys)) u () t :=
  ConcatClient.each_append (act := comparison)

def Complete (helpers : Bool) (p : IteratorFrom.Program) :=
  p.helper = helpers ∧ ∃ z, Ends (scriptCode p) initial () z

theorem completed_iff {p : IteratorFrom.Program} {z : Memory} :
    Ends (scriptCode p) initial () z ↔ IteratorFrom.Complete z p := by
  rw [relation,store_iff,code_eq,IteratorFrom.run_iff]

theorem passed {helpers : Bool} {p : IteratorFrom.Program} :
    IteratorFrom.Passed helpers p ↔ Complete helpers p :=
  and_congr Iff.rfl (exists_congr fun _ => completed_iff.symm)

theorem accepted {helpers : Bool} {p : IteratorFrom.Program} :
    p.accept helpers = true ↔ Complete helpers p := IteratorFrom.accept_iff.trans passed

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {helpers strict : Bool} :
    IteratorFrom.Pass helpers strict src ↔
    Accepted sys w IteratorFrom.lexAll IteratorFrom.parse strict src (Complete helpers) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl passed)

end JsProof.JSCert.Registered.FromClient
