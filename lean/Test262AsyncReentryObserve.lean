import Test262AsyncReentryJobs

/-!
The observation is computed in the runner. An independently specified
postcondition fixes both response identities and the exact callback
schedule, and distinguishes returning a Promise from reporting $DONE.
The budget is sufficient and necessary for any successful execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncReentry
open AsyncGeneratorQueue (Response)
open AsyncGeneratorRequests (ended)
open Async (undef)

def finalMessage (h : GeneratorMeta.Store) : Option Values.Text := do
  let o ← h.node 1
  let .data (.primitive (.text v)) true true true ← o.own (GeneratorMeta.key "message") | none
  pure v

structure View where
  phase : Phase := .completed
  issued : List Nat
  pending : List Nat := []
  replies : List (Nat × Response)
  ready : Bool := false
  caught : Option Async.Value := none
  order : Nat := 0
  seen : Option Phase := none
  checks : List Bool
  reports : List Async.Value := [undef]
  assignments : List Values.Text := []
  message : Option Values.Text := none
  history : List Stamp
  deriving Repr, DecidableEq

def view (s : Actor) : View :=
  {phase := s.phase,issued := s.queue.issued,pending := s.queue.pending,
   replies := s.queue.delivered,ready := s.ready,caught := s.caught,order := s.order,
   seen := s.seen,checks := s.checks,reports := s.reports,assignments := s.assignments,
   message := finalMessage s.heap,history := s.history}

def expected : Program → View
  | .one method inspect =>
    let first := match method with
      | .next => []
      | .ret => [Stamp.returning]
    {issued := [0],replies := [(0,ended)],
     checks := if inspect then [true,true,true] else [true],
     reports := if inspect then [undef] else [],
     history := first ++ (if inspect then [.inspect,.report] else [])}
  | .message text =>
    {issued := [0],replies := [(0,.reject (.object 1))],checks := [true],
     assignments := [text],message := some text,history := [.inspect,.report]}
  | .nested v (.returning arg _) _ _ _ =>
    {issued := [0,1,8],replies := [(0,.item (.scalar v) false),(1,.item (.scalar arg) true),(8,ended)],
     ready := true,order := 3,seen := some .executing,checks := List.replicate 10 true,
     history := [.yielding,.first,.returning,.rescueOuter,.middle,.last,.rescueInner,.report]}
  | .nested v (.throwing _) _ _ _ =>
    {issued := [0,1,6],replies := [(0,.item (.scalar v) false),(1,.reject (.object 0)),(6,ended)],
     caught := some (.object 0),order := 3,seen := some .completed,checks := List.replicate 6 true,
     history := [.yielding,.first,.middle,.last,.rescueOuter,.report]}

def driver (p : Program) : AsyncEdge.Driver Task Actor :=
  {start := start p,next := next p,accept := fun a => decide (view a = expected p)}

def checked (p : Program) : Bool := (driver p).check (expected p).history.length

abbrev Execution (p : Program) (s : World) (jobs : List (Async.Job Task)) (t : World) :=
  AsyncEdge.Execution (driver p) s jobs t

variable {p : Program} {s t : World} {jobs : List (Async.Job Task)}

theorem observed (h : Execution p s jobs t) : view t.data = expected p :=
  of_decide_eq_true h.accepted.1

theorem native_promise (h : Execution p s jobs t) :
    (s.tasks.lookup 0).isSome = true ∧ s.data.reports = [] := by
  have launch := h.start
  cases p with
  | one method inspect =>
    cases method <;> cases inspect <;> cases launch <;> exact ⟨rfl,rfl⟩
  | message _ => cases launch; exact ⟨rfl,rfl⟩
  | nested _ i _ _ _ => cases i <;> cases launch <;> exact ⟨rfl,rfl⟩

theorem ordered (h : Execution p s jobs t) :
    t.data.queue.delivered.map Prod.fst = t.data.queue.issued ∧ t.data.queue.pending = [] := by
  change (view t.data).replies.map Prod.fst = (view t.data).issued ∧ (view t.data).pending = []
  rw [observed h]
  cases p with
  | nested _ i _ _ _ => cases i <;> exact ⟨rfl,rfl⟩
  | _ => exact ⟨rfl,rfl⟩

theorem schedule (h : Execution p s jobs t) : jobs.map mark = (expected p).history := by
  have path := h.post (fun _ => True) Actor.history mark
    (fun _ _ h => ⟨trivial,(starts_empty h).1⟩)
    (fun _ _ _ _ _ h _ => ⟨trivial,recorded h⟩)
  exact path.2.symm.trans (congrArg View.history (observed h))

theorem exact_budget (h : Execution p s jobs t) (n : Nat) :
    (driver p).run n = some t ↔ (expected p).history.length ≤ n := by
  have len := congrArg List.length (schedule h)
  rw [List.length_map] at len
  rw [h.replay,len]

theorem check_iff (p : Program) : checked p = true ↔ (driver p).Passes := by
  constructor
  · exact AsyncEdge.Driver.checked
  · rintro ⟨s,js,t,h⟩
    have ok := (exact_budget h _).mpr (Nat.le_refl _)
    unfold checked AsyncEdge.Driver.check
    rw [ok]
    exact decide_eq_true h.accepted

theorem done_once (h : Execution p s jobs t) :
    t.data.reports = (if p.asyncFlag then [undef] else []) ∧
    t.tasks.queue = [] ∧ t.tasks.unhandled = [] := by
  refine ⟨?_,h.steps.empty,h.accepted.2⟩
  change (view t.data).reports = _
  rw [observed h]
  cases p with
  | nested _ i _ _ _ => cases i <;> rfl
  | _ => rfl

end JsProof.Test262.AsyncReentry
