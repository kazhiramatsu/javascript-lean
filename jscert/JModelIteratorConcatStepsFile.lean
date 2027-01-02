import JModelIteratorConcatCounters
import JModelIteratorConcatAbsent

/-!
The first trial starts with either a return counter, a fresh tracked realm or a shared next method. All later trials start in the exact previous post-state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatSteps
open Test262 Objects
open GeneratorMeta (V)
open IteratorPlan (Binding staticRead)
open IteratorTrace (Memory Response data root setLocal localValue helperProto reserve)
open IteratorBox.Driver (Actions core byRequest property)
open IteratorConcat (Session initial installed)
open Iteration.Helper (Request phase)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch
  isolate isolate_eq update update_eq)
open IteratorConcatSteps (Trial Counts Observations Extra Closing actions arguments setup
  matchesExpected current withCount shared)
open IteratorFrom (ObjectResult)
open GeneratorMeta (key)
open ConcatClient (begin begin_eq ask store_ask effect_ask each each_eq)


def start : IteratorConcatSteps.Program → Memory
  | .counted n _ => withCount n
  | .abrupt _ _ _ _ => initial
  | .noReturn r _ => (shared r).2

def scriptCode : IteratorConcatSteps.Program → Code Memory Unit
  | .counted _ xs => each counted xs
  | .abrupt n r q xs => each (tracked n r q) xs
  | .noReturn r xs => each (without (shared r).1) xs

theorem code_eq (p : IteratorConcatSteps.Program) :
    store (scriptCode p) (start p) = p.run := by
  cases p with
  | counted => exact each_eq counted_eq _ _
  | abrupt => exact each_eq (tracked_eq _ _ _) _ _
  | noReturn => exact each_eq (without_eq _) _ _

def Complete (p : IteratorConcatSteps.Program) := ∃ z, Ends (scriptCode p) (start p) () z

theorem completed_iff {p : IteratorConcatSteps.Program} {z : Memory} :
    Ends (scriptCode p) (start p) () z ↔ IteratorConcatSteps.Passed p z := by
  rw [relation,store_iff,code_eq,IteratorConcatSteps.run_iff]

theorem accepted {p : IteratorConcatSteps.Program} : p.both = true ↔ Complete p := by
  rw [IteratorConcatSteps.check_iff]
  exact exists_congr fun _ => completed_iff.symm

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {strict : Bool} :
    IteratorConcatSteps.Pass strict src ↔
    Accepted sys w IteratorConcatSteps.lexAll IteratorConcatSteps.parse strict src Complete := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,z,lex,read,ran⟩
    exact ⟨ts,p,lex,read,z,completed_iff.mpr ran⟩
  · rintro ⟨ts,p,lex,read,z,ran⟩
    exact ⟨ts,p,z,lex,read,completed_iff.mp ran⟩

end JsProof.JSCert.Registered.ConcatSteps
