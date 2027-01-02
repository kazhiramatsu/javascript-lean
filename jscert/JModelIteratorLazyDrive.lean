import JModelIteratorLazyStep
import JModelIteratorConcatScan

/-!
A demand consumes one unit of budget per transition. Reaching a yield, completion or throw stops the drive. A failed outer next exits unchanged even on a skipped item, whereas a failed inner next has to close the outer iterator.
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

open Iteration.Helper (Exit Reaches)
open Keyed.Constructor (Reason)
open ConcatPlan (pack packed)

def drive (f : Closure S) : Nat → Point → Code (Heap S) (Cursor × Exit)
  | 0,_ => .blocked "request exceeded the helper budget"
  | n+1,p =>
    (tick f p).bind fun
      | .more next => drive f n next
      | .endAt cursor exit => .done (cursor,exit)

theorem drive_eq (f : Closure S) (budget : Nat) (p : Point) (h : Heap S) :
    effect (drive f budget p) h = (Iteration.Helper.drive f h p budget).map pack := by
  induction budget generalizing p h with
  | zero => rfl
  | succ n ih =>
    rw [drive,sequence,tick_eq,Iteration.Helper.drive]
    apply ConcatPlan.bind_map
    rintro ⟨event,t⟩
    cases event with
    | more => exact ih _ _
    | endAt => rfl

theorem drive_iff {n : Nat} {exit : Exit} :
    Ends (drive f n p) h (c,exit) u ↔ ∃ k, k ≤ n ∧ Reaches f h p k (c,exit,u) := by
  rw [relation,Flow.Linear.runs_iff,drive_eq,packed,Iteration.Helper.drive_iff]

theorem outer_failure {w : Bool} {atOp} {why : Reason}
    (rule : action p = .stepOuter w)
    (failed : Ends (step f.hooks w f.outer) h (.failed atOp why) u) :
    Ends (tick f p) h (.endAt p.cursor (failure why)) u :=
  tick_iff.mpr (.outer rule (step_iff.mp failed) rfl)

theorem inner_failure {r : Record} {atOp} {why : Reason}
    (rule : action p = .stepInner r)
    (failed : Ends (step f.hooks true r) h (.failed atOp why) u)
    {exit : Exit} {v : Heap S}
    (closed : Ends (close f.hooks f.outer.iterator (failure why)) u exit v) :
    Ends (tick f p) h (.endAt p.cursor exit) v := by
  rw [tick,rule]
  exact AsyncMachine.bind.mpr ⟨_,_,failed,
    AsyncMachine.bind.mpr ⟨_,_,closed,relation.mpr Flow.Runs.done⟩⟩

end JsProof.JSCert.Registered.IteratorLaziness
