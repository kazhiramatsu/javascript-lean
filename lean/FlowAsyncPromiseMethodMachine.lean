import FlowAsyncPromiseMethodScript
import FlowJobQueue
import Test262PromiseMethodCorrect

/-! The outer machine handles one request per drain, so neither launch
    nor a VM step assumes a bound on the reaction queue. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseMethodComposition
open Async (Outcome)
open PromiseMethod (World Pair Link Job)
open Flow (Runs)


variable {S Q R : Type}

theorem fits (l : Flow.Component World Empty Empty S Q R) (m : Flow.System S Q R) :
    l.Fits smallVM m :=
  ⟨fun q => (nomatch q),fun q => nomatch q⟩

abbrev Code := Flow.Plan World Unit (List Job)
abbrev System := Flow.System World Unit (List Job)

def direct : Flow.Component World Empty Empty World Unit (List Job) where
  view := id
  put _ := id
  read_put _ _ := rfl
  put_read _ := rfl
  last _ _ _ := rfl
  send := Empty.elim
  pack := Empty.elim
  unpack _ := none
  roundtrip r := nomatch r

theorem direct_iff {m : System} {x : Small Unit} {s t : World} :
    Runs m (direct.lift id x) s () t ↔ Runs smallVM x s () t := by
  rw [(fits direct m).runs_iff]
  exact ⟨fun h => h.1,fun h => ⟨h,rfl⟩⟩

def scheduler : QueueComposition.Scheduler World Job Unit (List Job) :=
  ⟨(),id,some,fun _ => rfl,fun j => direct.lift id (handle j)⟩

def expand (_ : Unit) := scheduler.dispatch PromiseMethod.engine
abbrev machine := Flow.plain expand

theorem installed : scheduler.Fits PromiseMethod.engine machine :=
  ⟨fun _ => trivial,rfl,fun j s _ => direct_iff.trans (handle_exact s j)⟩

def launch (p : PromiseMethod.Program) : Code Unit :=
  direct.lift id (scriptCode p.statements)

def run (p : PromiseMethod.Program) : Code (World × List Job) :=
  (launch p).bind fun _ => .read fun first =>
    scheduler.drain.bind fun js => .done (first,js)

def compile (p : PromiseMethod.Program) : Code (World × List Job) :=
  (run p).bind fun log => .read fun t =>
    if t.verdict = .complete then .done log else .blocked "incomplete Promise test"

def Drained (p : PromiseMethod.Program) (helpers : Bool) (first : World) (js : List Job)
    (last : World) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (run p) {helpers})
    (Flow.VM.start (.done (first,js)) last)

def Trace (p : PromiseMethod.Program) (helpers : Bool) (first : World) (js : List Job)
    (last : World) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (compile p) {helpers})
    (Flow.VM.start (.done (first,js)) last)

variable {p : PromiseMethod.Program} {helpers : Bool} {s t : World} {js : List Job}

theorem launch_iff : Runs machine (launch p) {helpers} () s ↔ p.launch helpers = some s :=
  direct_iff.trans (script_exact _ _)

theorem drained_iff : Drained p helpers s js t ↔
    p.launch helpers = some s ∧ Reactions.Runs PromiseMethod.engine s js t := by
  rw [Drained,Flow.VM.execution_iff,run,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,start,more⟩
    obtain ⟨history,v,jobs,last⟩ := Runs.bind_iff.mp (Runs.read_iff.mp more)
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp last
    cases eq
    exact ⟨launch_iff.mp start,installed.exact.mp jobs⟩
  · rintro ⟨start,jobs⟩
    exact ⟨(),_,launch_iff.mpr start,.read (Runs.bind_iff.mpr ⟨_,_,installed.exact.mpr jobs,.done⟩)⟩

theorem execution_iff : Trace p helpers s js t ↔ PromiseMethod.Execution p helpers s js t := by
  rw [Trace,Flow.VM.execution_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨⟨first,history⟩,last,run,accepted⟩
    rw [Runs.read_iff] at accepted
    split at accepted
    · rename_i ok
      obtain ⟨eq,rfl⟩ := Runs.done_iff.mp accepted
      cases eq
      obtain ⟨a,b⟩ := drained_iff.mp (Flow.VM.execution_iff.mpr run)
      exact ⟨a,b,last.verdict_iff.mp ok⟩
    · cases accepted
  · intro ok
    refine ⟨(s,js),t,Flow.VM.execution_iff.mp (drained_iff.mpr ⟨ok.start,ok.steps⟩),?_⟩
    rw [Runs.read_iff,ite_eq_left (t.verdict_iff.mpr ok.accepted)]
    exact .done

theorem Trace.replay (h : Trace p helpers s js t) (n : Nat) :
    p.run helpers n = some t ↔ js.length ≤ n := (execution_iff.mp h).replay n

theorem Trace.effects (h : Trace p helpers s js t) : PromiseMethod.Post p helpers s js t :=
  (execution_iff.mp h).effects

end JsProof.Test262.PromiseMethodComposition
