import FlowModuleDeferredGraphLaunch

/-!
Mark a dependency before gathering child tasks. The pending stack
contains a distinct run command after those visits. A repeated visit
to a shared node adds no work even if that node is still suspended.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDeferredGraphComposition
open ModuleDeferredGraph (World Task Edge Parent Promises Reaction awaited ended quiet)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

open ModuleDeferredGraph (visits)

def dispatch (p : Graph) : Task → Code World (List Task)
  | .run x children body => (launch x children body).bind fun _ => .done []
  | .visit x stack =>
    .read fun w =>
      if stack.contains x then .blocked "dependency cycle"
      else if w.started.contains x then .done []
      else fetch (p.find x) fun d =>
        .write {w with started := x::w.started} <|
          (collect p d.edges []).bind fun names =>
            .done (visits names (x::stack) ++ [.run x names d.body])

theorem dispatch_eq (p task w) : effect (dispatch p task) w =
    (ModuleDeferredGraph.expand p w task).map Prod.swap := by
  cases task with
  | run =>
    rw [dispatch,Flow.Linear.sequence,launch_eq,ModuleDeferredGraph.expand]
    cases ModuleDeferredGraph.launch _ _ _ _ <;> rfl
  | visit x stack =>
    rw [dispatch,effect,ModuleDeferredGraph.expand]
    cases stack.contains x with
    | true => rfl
    | false =>
      cases w.started.contains x with
      | true => rfl
      | false =>
        cases p.find x with
        | none => rfl
        | some d =>
          change effect (Flow.Plan.bind (collect p d.edges []) _) {w with started := x::w.started} =
            Option.map _ (Option.bind (ModuleDeferredGraph.collect _ _ _ _) _)
          rw [Flow.Linear.sequence,collect_eq]
          cases ModuleDeferredGraph.collect _ _ _ _ <;> rfl

variable {p : Graph} {w t : World} {xs : List Task}

theorem dispatch_iff {task : Task} :
    Runs machine (dispatch p task) w xs t ↔ ModuleDeferredGraph.expand p w task = some (t,xs) := by
  rw [Flow.Linear.runs_iff,dispatch_eq]
  rcases ModuleDeferredGraph.expand _ _ _ with _|⟨_,_⟩ <;>
    constructor <;> intro h <;> cases h <;> rfl

theorem reused (p : Graph) {x} (seen : w.started.contains x = true) :
    Runs machine (dispatch p (.visit x [])) w [] w :=
  dispatch_iff.mpr (ModuleDeferredGraph.shared_visit _ seen)

abbrev walk (p : Graph) := Flow.WorkStack.walk (dispatch p)
abbrev Walks (p : Graph) := Flow.WorkStack.Trace (dispatch p)

theorem walk_eq (p n xs w) :
    effect (walk p n xs) w = (ModuleDeferredGraph.walk p n w xs).map (Prod.mk ()) := by
  induction n generalizing xs w with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons task rest =>
      rw [walk,Flow.WorkStack.walk,Flow.Linear.sequence,dispatch_eq,ModuleDeferredGraph.walk]
      rcases ModuleDeferredGraph.expand _ _ _ with _|⟨u,new⟩
      · rfl
      · exact ih _ _

theorem walks_iff : Walks p w xs t ↔ ModuleDeferredGraph.Executes p w xs t := by
  constructor
  · rintro ⟨n,trace⟩
    have result := Flow.Linear.trace_iff.mp trace
    rw [walk_eq] at result
    cases h : ModuleDeferredGraph.walk p n w xs with
    | none => rw [h] at result; cases result
    | some v =>
      rw [h] at result
      cases result
      exact ModuleDeferredGraph.executed h
  · intro h
    induction h with
    | empty => exact Flow.WorkStack.nil_iff.mpr rfl
    | step first _ ih => exact Flow.WorkStack.cons_iff.mpr ⟨_,_,dispatch_iff.mpr first,ih⟩

theorem executes_append {ys : List Task} :
    ModuleDeferredGraph.Executes p w (xs ++ ys) t ↔
      ∃ mid, ModuleDeferredGraph.Executes p w xs mid ∧ ModuleDeferredGraph.Executes p mid ys t := by
  rw [← walks_iff,Walks,Flow.WorkStack.append]
  exact exists_congr fun _ => and_congr walks_iff walks_iff

end JsProof.Test262.ModuleDeferredGraphComposition
