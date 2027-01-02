import JModelIteratorConcatCounts
import JModelIteratorConcatOrder
import JModelIteratorConcatDone

/-!
The array comparisons switch among indexed loops, counted acquisition, logged opening order and a getter check after Array.from. Each selected branch starts in the script’s array realm and checks its own observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatArrays
open Test262 Objects
open GeneratorMeta (V)
open IteratorPlan (Binding staticRead)
open IteratorTrace (Memory Response data root setLocal localValue helperProto reserve)
open IteratorBox.Driver (Actions core byRequest property)
open IteratorConcat (Session installed)
open Iteration.Helper (Request phase)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch
  isolate isolate_eq update update_eq)
open IteratorConcatArrays (initial hooks pending ops)
open IteratorInner.ValuesPath (actions)
open IteratorTrace (Cell arrayProto)
open GeneratorMeta (key)
open Assignment.Closing (Hooks)
open ConcatClient (begin begin_eq ask effect_ask store_ask)

def scriptCode : IteratorConcatArrays.Program → Code Memory Unit
  | .loop p => check p
  | .counts p => counted p
  | .order p => ordered p
  | .done n k v => done n k v

theorem code_eq (p : IteratorConcatArrays.Program) :
    store (scriptCode p) initial = p.run := by
  cases p with
  | loop => exact check_eq _
  | counts => exact counted_eq _
  | order => exact ordered_eq _
  | done => exact done_eq _ _ _

def Completed (flag : Bool) (p : IteratorConcatArrays.Program) :=
  p.helper = flag ∧ ∃ z, Ends (scriptCode p) initial () z

variable {flag strict : Bool} {p : IteratorConcatArrays.Program}

theorem trace_iff {z : Memory} :
    Ends (scriptCode p) initial () z ↔ IteratorConcatArrays.Complete z p := by
  rw [relation,store_iff,code_eq,IteratorConcatArrays.run_iff]

theorem complete_iff : Completed flag p ↔ IteratorConcatArrays.Passed flag p :=
  and_congr Iff.rfl (exists_congr fun _ => trace_iff)

theorem accepted : p.accept flag = true ↔ Completed flag p :=
  IteratorConcatArrays.accept_iff.trans complete_iff.symm

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} :
    IteratorConcatArrays.Pass flag strict src ↔
    Accepted sys w IteratorConcatArrays.lexAll IteratorConcatArrays.parse strict src (Completed flag) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl complete_iff.symm)

end JsProof.JSCert.Registered.ConcatArrays
