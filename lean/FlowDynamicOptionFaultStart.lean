import FlowDynamicOptionBoundary
import FlowAsyncEdgeDriver
import Test262DynamicOptionQueue

/-!
Every call must actually reject during argument processing. Keep the
reason and the effects for each one before generating the corresponding
native operations and installing the Promise.all handlers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicOptionComposition.Fault
open DynamicOption
open Flow.Linear (Code effect fetch insist machine expansion isolate)
open Flow (Runs)

open DynamicOption.Fault (Failure World Issues Issued launch)
open AsyncGeneratorBrand (Job)
abbrev Client := DynamicOption.Fault.Program

variable {W : Type}

def rejectOnly (c : Call) : Code W Failure :=
  (perform c).bind fun
    | (.reject reason,events) => .done ⟨reason,events⟩
    | (.request ..,_) => .blocked "expected a rejected import"

theorem rejectOnly_eq (c : Call) (s : W) :
    effect (rejectOnly c) s = (DynamicOption.Fault.rejectedCall c).map (fun f => (f,s)) := by
  rw [rejectOnly,Flow.Linear.sequence,perform_eq,DynamicOption.Fault.rejectedCall]
  rcases c.evaluate with _|⟨a,log⟩
  · rfl
  · cases a <;> rfl

def collect : List Call → Code W (List Failure)
  | [] => .done []
  | c :: cs => (rejectOnly c).bind fun first =>
    (collect cs).bind fun rest => .done (first :: rest)

theorem collect_eq (cs : List Call) (s : W) :
    effect (collect cs) s = (DynamicOption.Fault.collectFailures cs).map (fun xs => (xs,s)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [collect,Flow.Linear.sequence,rejectOnly_eq,DynamicOption.Fault.collectFailures]
    rcases DynamicOption.Fault.rejectedCall c with _|f
    · rfl
    · dsimp only [Option.map,Bind.bind,Option.bind]
      rw [Flow.Linear.sequence,ih]
      cases DynamicOption.Fault.collectFailures cs <;> rfl

def start (p : Client) : Code World Unit :=
  (collect p.calls).bind fun failures =>
    AsyncEdgeComposition.send (some (p.first,launch 0 failures ++ p.suffix))

theorem start_eq (p : Client) (s : World) :
    effect (start p) s = effect (AsyncEdgeComposition.send p.driver.start) s := by
  rw [start,Flow.Linear.sequence,collect_eq,DynamicOption.Fault.Program.driver]
  dsimp only [DynamicOption.Fault.Program.commands]
  rcases DynamicOption.Fault.collectFailures p.calls with _|fs <;> rfl

def implementation (p : Client) : AsyncEdgeComposition.Implementation p.driver where
  start := start p
  next := (AsyncEdgeComposition.standard p.driver).next
  launch seed t := by
    rw [start_eq]
    exact AsyncEdgeComposition.send_iff
  react := (AsyncEdgeComposition.standard p.driver).react

theorem launch_trace {p : Client} {s t : World} (run : Runs machine (start p) s () t) :
    ∃ failures, Issued p.calls failures ∧ t.data = p.first ∧
      Runs machine (AsyncEdgeComposition.issue (launch 0 failures ++ p.suffix))
        {s with data := p.first} () t := by
  rw [start,Flow.Runs.bind_iff] at run
  obtain ⟨fs,u,first,rest⟩ := run
  rw [Flow.Linear.runs_iff,collect_eq] at first
  obtain ⟨failures,checked,eq⟩ := Objects.Assign.map_some first
  cases eq
  have applied := DynamicOption.Fault.all_issued checked
  change Runs machine (.read fun state => .write {state with data := p.first}
      (AsyncEdgeComposition.issue (launch 0 fs ++ p.suffix))) s () t at rest
  rw [Flow.Runs.read_iff,Flow.Runs.write_iff] at rest
  exact ⟨_,applied,(AsyncEdgeComposition.issue_iff.mp rest).2.symm,rest⟩

end JsProof.Test262.DynamicOptionComposition.Fault
