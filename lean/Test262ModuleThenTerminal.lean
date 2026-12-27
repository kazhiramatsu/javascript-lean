import Test262ModuleThenTrace

/-!
The successful terminal state includes the entire job log, all
comparisons, generator and helper invocation counts and the actual
completion value. A failed observation requires a reported harness
exception. Neither a missing job nor evaluator exhaustion can pass.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleThen
open Values

open ModuleDynamic (returned assertionFailed)
open Objects

def Frame.extra : Frame → Nat
  | .generatorCount _ => 1
  | _ => 0

def Request.expected (r : Request) : Nat :=
  (r.program.body.filter Action.comparison).length + r.program.frame.extra

def Request.helperCalls (r : Request) : Nat :=
  (r.program.body.filter Action.helper).length

def Request.results (r : Request) : List Bool :=
  match r.program.frame with
  | .generatorCount _ => [true,true]
  | _ => [true]

def valid (r : Request) (s : State) : Bool :=
  decide (s.engine.unhandled = []) && decide (s.events = r.operations) &&
  decide (s.reports = [returned]) && decide (s.comparisons = r.results) &&
  decide (s.view.comparisons = r.expected) && decide (s.view.world.helpers = r.helperCalls) &&
  decide (s.view.count = r.program.frame.extra)

def failed (r : Request) (s : State) : Bool :=
  decide (s.engine.unhandled = []) && decide (s.events = r.operations) &&
  decide (s.reports = [assertionFailed]) &&
  (decide (s.comparisons = [false]) || decide (s.comparisons = [false,true]))

structure Delivered (r : Request) (s : State) : Prop where
  quiet : s.engine.unhandled = []
  trace : s.events = r.operations
  reports : s.reports = [returned]
  results : s.comparisons = r.results
  comparisons : s.view.comparisons = r.expected
  helpers : s.view.world.helpers = r.helperCalls
  counter : s.view.count = r.program.frame.extra

theorem delivered {r s} (h : valid r s = true) : Delivered r s := by
  simp only [valid,Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := h
  exact ⟨of_decide_eq_true a,of_decide_eq_true b,of_decide_eq_true c,of_decide_eq_true d,
    of_decide_eq_true e,of_decide_eq_true f,of_decide_eq_true g⟩

theorem failure {r s} (h : failed r s = true) : s.reports = [assertionFailed] := by
  obtain ⟨first,_⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_,report⟩ := Bool.and_eq_true_iff.mp first
  exact of_decide_eq_true report

theorem disjoint {r s} (h : failed r s = true) : ¬ Delivered r s := by
  intro ok
  cases (failure h).symm.trans ok.reports

def evaluate (r : Request) : Option State := do
  let w ← r.execute
  guard (r.noThen w)
  let first ← initial r w
  run r (r.operations.length + 1) first

structure Executes (r : Request) (last : State) : Prop where
  evaluation : ∃ w first,
    ModuleEffects.Evaluated (ModuleGlobal.model ModuleGlobal.standard) [r.target] r.name w ∧
    ModuleLive.member r.db w.locals "then" r.ns = some (.value ModuleLive.undef) ∧
    initial r w = some first ∧ Drives r first last
  empty : last.engine.queue = []

theorem executed {r last} (h : evaluate r = some last) : Executes r last := by
  unfold evaluate at h
  obtain ⟨w,linked,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨_,value,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨first,init,h⟩ := Assign.bind_some_iff.mp h
  have d := driven h
  exact ⟨⟨w,first,Request.executed linked,of_decide_eq_true (ModuleTree.allowed value),
    init,d⟩,d.stops⟩

end JsProof.Test262.ModuleThen
