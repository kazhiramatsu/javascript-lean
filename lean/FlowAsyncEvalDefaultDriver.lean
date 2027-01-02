import FlowAsyncEvalDefaultCall
import FlowAsyncEdgePlan
import Test262AsyncEvalDefaultPost

/-!
Run parameter evaluation in a private call frame. Install allocations,
settlement and subscriptions as individual promise-table operations.
A failed counter continuation reports its error, then the last reaction
reports again. The final observer must reject that history.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncEvalDefaultComposition
open Flow.Linear
open AsyncEvalParams (Frame reserve assignSlot makeArguments)
open AsyncEvalDefault (Callable Declaration fillSlots place)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {f : Callable} {d : Declaration}
open AsyncEvalDefault (Effect Client Exit early continueCall invoke client)
variable {old : Nat} {p : AsyncEvalDefault.Program} {c : Client}
open AsyncEvalDefault (State World driver ok syntaxObject failure jobs success)
variable {s t : World} {js : List AsyncEvalDefault.Job}


abbrev Batch := AsyncEdgeComposition.Output AsyncEvalDefault.Task State
abbrev Emit := Code World Batch

def schedule (c : Client) : Emit :=
  if c.promise then
    let pending := if c.syntaxFailure then Async.Outcome.rejected syntaxObject else ok
    .done ({},[.alloc,.settle 0 pending,.alloc,.on 0 .watch,
        .alloc,.on 1 .counter,.alloc,.on 2 .report])
  else
    if c.syntaxFailure && c.constructorOK then
      .done ({probes := [.throws true,.count c.countOK]},[])
    else .done ({probes := [.throws false]},[])

def start (p : AsyncEvalDefault.Program) (d : Declaration) : Emit :=
  (isolate (seed 0) (observe p d)).bind fun result => schedule result.1

theorem schedule_eq (c : Client) (s : World) :
    effect (schedule c) s = (AsyncEvalDefault.launch c).map (fun v => (v,s)) := by
  unfold schedule AsyncEvalDefault.launch
  cases c.promise <;> cases (c.syntaxFailure && c.constructorOK) <;> rfl

theorem start_eq (p : AsyncEvalDefault.Program) (d : Declaration) (s : World) :
    effect (start p d) s = (driver (client p d)).start.map (fun v => (v,s)) := by
  rw [start,sequence,isolate_eq,observe_eq]
  exact schedule_eq _ _

def report (s : State) (n : Nat) (v : Async.Value) : Emit :=
  .done ({s with reports := s.reports ++ [v]},[.settle n ok])

def react (c : Client) (s : State) : AsyncEvalDefault.Job → Emit
  | (.watch,.fulfilled _) => .done (s,[.settle 1 (failure 0)])
  | (.watch,.rejected (.object 0)) =>
    .done ({s with probes := s.probes ++ [.errorClass c.constructorOK]},
      [.settle 1 (if c.constructorOK then ok else failure 1)])
  | (.counter,.fulfilled _) =>
    .done ({s with probes := s.probes ++ [.count c.countOK]},
      [.settle 2 (if c.countOK then ok else failure 2)])
  | (.counter,.rejected e) => report s 2 e
  | (.report,.fulfilled v) | (.report,.rejected v) => report s 3 v
  | _ => .blocked "unexpected rejection object"

def deliver (c : Client) (s : State) (j : AsyncEvalDefault.Job) : Emit :=
  (react c s j).bind fun out =>
    .done ({out.1 with path := s.path ++ [j.1]},out.2)

theorem deliver_eq (c : Client) (fresh : Nat) (w : State)
    (j : AsyncEvalDefault.Job) (s : World) :
    effect (deliver c w j) s = ((driver c).next fresh w j).map (fun x => (x,s)) := by
  rcases j with ⟨channel,result⟩
  cases channel <;> cases result <;> try rfl
  rename_i v
  cases v <;> try rfl
  rename_i i
  cases i <;> rfl

def plans (p : AsyncEvalDefault.Program) (d : Declaration) :
    AsyncEdgeComposition.Plans (driver (client p d)) where
  start := start p d
  next _ := deliver (client p d)
  start_eq := start_eq p d
  next_eq := deliver_eq (client p d)

def Execution (p : AsyncEvalDefault.Program) (d : Declaration) (s : World)
    (js : List AsyncEvalDefault.Job) (t : World) :=
  (plans p d).implementation.Trace s js t

theorem execution_iff :
    Execution p d s js t ↔ AsyncEdge.Execution (driver (client p d)) s js t :=
  (plans p d).implementation.trace_iff

theorem observed (h : Execution p d s js t) :
    (∃ more, js = s.tasks.queue ++ more ∧ Async.Change s.tasks t.tasks more) ∧
    js.map Prod.fst = (success p.fn.promise).path ∧ t.data = success p.fn.promise ∧
    t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧
    ∀ fuel, (driver (client p d)).run fuel = some t ↔ jobs p.fn.promise ≤ fuel :=
  ⟨(execution_iff.mp h).queue,AsyncEvalDefault.observer (execution_iff.mp h)⟩

end JsProof.Test262.AsyncEvalDefaultComposition
