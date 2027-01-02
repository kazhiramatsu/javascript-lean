import FlowClassicForLabelRow
import Test262ClassicForLabelProgram

/-!
The outer action invokes an entire row on its current state. Reset
preserves prior writes. A local continue proceeds in the inner loop,
while an outer continue skips the rest of the row.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForLabelComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models within within_iff execution_iff Execution)
open ClassicForLabel (Counter Transfer Target State jump discharge takeSingle takePair digit inner)
open ForOf (Exit)
variable {S : Type} {how : Transfer} {target : Target} {cut limit : Nat}
  {s t : ClassicForLabel.State}
open ClassicForLabel (Layout outer Job)
variable {j : Job} {layout : Layout} {jobs : List Job} {p : ClassicForLabel.Program}


def statement (how : Transfer) (cut : Nat) : Layout → Code ClassicForLabel.State Exit
  | .single => .read fun s =>
    if takeSingle how cut s.i then .done (jump how .nearest)
    else append (ClassicForLabel.digit s.i)
  | .pairs target => row how cut target

def forLoop (how : Transfer) (cut limit : Nat) (layout : Layout) :=
  counter (outer how cut limit layout) (statement how cut layout)

theorem forLoop_models (how cut limit layout) :
    Models (forLoop how cut limit layout) (outer how cut limit layout).machine := by
  apply counter_models
  intro s
  cases layout with
  | single =>
    change effect (statement how cut .single) s = some (ClassicForLabel.singleStep how cut s)
    rw [statement,effect,ClassicForLabel.singleStep]
    cases takeSingle how cut s.i <;> rfl
  | pairs target => exact row_eq how cut target s

def perform (how : Transfer) (cut limit : Nat) (layout : Layout) : Code ClassicForLabel.State Exit :=
  (modify ClassicForLabel.State.reset).bind fun _ =>
    deliver (forLoop how cut limit layout) (outer how cut limit layout).labels (limit+1) "outer"

theorem perform_eq (how cut limit layout s) :
    effect (perform how cut limit layout) s = some (ClassicForLabel.perform how cut limit layout s) := by
  obtain ⟨_,_,enough,ran,eq⟩ := ClassicForLabel.outer_execution how cut limit layout s
  rw [perform,resume,modify_eq,eq]
  exact deliver_eq (forLoop_models ..) enough ran _

theorem same_local (how cut limit s) :
    effect (perform how cut limit (.pairs .nearest)) s =
      effect (perform how cut limit (.pairs .nested)) s := by
  rw [perform_eq,perform_eq,ClassicForLabel.same_local]

def command (j : Job) : Code ClassicForLabel.State Unit :=
  (perform j.how j.cut j.limit j.layout).bind fun
    | .normal _ => .read fun t => require (t.text = j.expected) (.done ())
    | _ => .blocked "expected normal outer completion"

theorem command_eq (j : Job) (s : ClassicForLabel.State) :
    store (command j) s = j.check s := by
  rw [command,store_bind,perform_eq,Job.check,Job.perform]
  obtain ⟨exit,t⟩ := ClassicForLabel.perform j.how j.cut j.limit j.layout s
  cases exit with
  | normal =>
    dsimp only [Bind.bind,Option.bind]
    rw [store_read,require]
    by_cases hit : t.text = j.expected
    · rw [ite_eq_left hit,ite_eq_left hit]; rfl
    · rw [ite_eq_right hit,ite_eq_right hit]; rfl
  | _ => rfl

theorem complete_iff : Trace (command j) s () t ↔ ClassicForLabel.Complete j s t := by
  rw [Trace,store_trace,command_eq,Job.check_iff]

end JsProof.Test262.ClassicForLabelComposition
