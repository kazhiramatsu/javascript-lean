import FlowAsyncEvalParamsInspect
import FlowAsyncEdgePlan

/-! Install the two subscriptions in order, including already-settled
sources. Both the success and failure paths of the final report publish a
signal. A fulfilled watch therefore causes two signals, outside success. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncEvalParamsComposition
open Flow.Linear (Code effect fetch)
open AsyncEvalParams (Global Store Attempt Route Observation)

abbrev Reply := AsyncEdgeComposition.Output AsyncEvalParams.Reaction Observation
abbrev JobPlan := Code AsyncEvalParams.World Reply

def start : Channel → JobPlan
  | .immediate probes => inspect probes (fun a => .done (⟨a,[]⟩,[]))
  | .later reject _ =>
    .done ({},[.alloc,.settle 0 (if reject then AsyncEvalParams.syntaxRejection else Async.unitResult),
      .alloc,.on 0 .watch,.alloc,.on 1 .report])

def signal (w : Observation) (child : Nat) (v : Async.Value) : JobPlan :=
  .read fun _ => .done ({w with signals := w.signals ++ [v]},[.settle child Async.unitResult])

def deliver (c : Channel) (w : Observation) : AsyncEvalParams.Job → JobPlan
  | (.watch,.rejected (.object 0)) =>
    match c with
    | .immediate _ => .blocked "synchronous activation"
    | .later _ probes =>
      inspect probes fun a =>
        let out := if a.success then Async.unitResult else Async.Outcome.rejected AsyncEvalParams.testError
        .done ({w with checked := a},[.settle 1 out])
  | (.watch,.fulfilled v) => signal w 1 v
  | (.report,.fulfilled v) | (.report,.rejected v) => signal w 2 v
  | _ => .blocked "wrong rejection"

theorem start_eq (c : Channel) (s : AsyncEvalParams.World) :
    effect (start c) s = c.route.begin.map (fun x => (x,s)) := by
  cases c with
  | immediate p => rw [start,inspect_eq]; rfl
  | later => rfl

theorem deliver_eq (c : Channel) (fresh : Nat) (w : Observation)
    (j : AsyncEvalParams.Job) (s : AsyncEvalParams.World) :
    effect (deliver c w j) s = (c.route.react fresh w j).map (fun x => (x,s)) := by
  rcases j with ⟨channel,result⟩
  cases channel <;> cases result <;> try rfl
  rename_i v
  cases v <;> try rfl
  rename_i i
  cases i <;> try rfl
  cases c with
  | immediate => rfl
  | later => rw [deliver,inspect_eq]; rfl

def Channel.plans (c : Channel) : AsyncEdgeComposition.Plans c.route.driver where
  start := start c
  next _ := deliver c
  start_eq := start_eq c
  next_eq := deliver_eq c

def Delivery (c : Channel) (s : AsyncEvalParams.World)
    (jobs : List AsyncEvalParams.Job) (t : AsyncEvalParams.World) :=
  c.plans.implementation.Trace s jobs t

theorem delivery_iff {c : Channel} {s jobs t} :
    Delivery c s jobs t ↔ AsyncEdge.Execution c.route.driver s jobs t :=
  c.plans.implementation.trace_iff

theorem queue {c : Channel} {s jobs t} (h : Delivery c s jobs t) :
    ∃ added, jobs = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added :=
  (delivery_iff.mp h).queue

end JsProof.Test262.AsyncEvalParamsComposition
