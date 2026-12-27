import Test262AsyncConstructQueue

/-!
Method response order and handler order are validated separately.
A successful first handler followed by then(undefined,$DONE) queues a
pass-through job. Only the final handler should notify the harness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncConstruct
open AsyncGeneratorQueue (Response)
open AsyncGeneratorRequests (ended)
open Async (undef)

def deliver (a : Actor) (id : Nat) (out : Async.Outcome) : Option Response := do
  let r ← a.queue.find id
  guard (out = r.result id)
  pure r

def notification (s : Actor) (value : Async.Value) (dst : Nat) : Transition :=
  some ({s with reports := s.reports ++ [value]},[.settle dst (.fulfilled undef)])

def compare (c : Call) (a : Actor) (id dst : Nat) (out : Async.Outcome) : Transition := do
  let .item v done ← deliver a id out | none
  let exp := if id = 0 then c.first.getD c.last else c.last
  let ok := [v.same (.scalar exp.value),decide (done = exp.done)]
  guard (ok.all (fun b => b))
  pure ({a with checks := a.checks ++ ok},[.settle dst (.fulfilled undef)])

def rejectCheck (s : Actor) (out : Async.Outcome) : Transition := do
  let r ← deliver s 0 out
  let ok := match r with
    | .item .. => false
    | .reject e => syntaxInstance e
  pure (s,[.settle 1 (if ok then .fulfilled undef else .rejected (.testError 1))])

def dispatch (p : Program) (s : Actor) : Async.Job Task → Transition
  | (.yieldValue,out) => yieldValue s out
  | (.compare id dst,out) => do
    let .invoke c := p | none
    compare c s id dst out
  | (.rejection,out) => rejectCheck s out
  | (.forward,.fulfilled v) => some (s,[.settle 3 (.fulfilled v)])
  | (.forward,.rejected e) => notification s e 3
  | (.report dst,.fulfilled v) | (.report dst,.rejected v) => notification s v dst

def next (p : Program) (_ : Nat) (s : Actor) (j : Async.Job Task) : Transition := do
  let (t,ops) ← dispatch p s j
  pure ({t with history := s.history ++ [j.1]},ops)

structure View where
  issued : List Nat
  pending : List Nat := []
  replies : List (Nat × Response)
  checks : List Bool
  reports : List Async.Value := [undef]
  history : List Task
  deriving Repr, DecidableEq

def view (s : Actor) : View :=
  ⟨s.queue.issued,s.queue.pending,s.queue.delivered,s.checks,s.reports,s.history⟩

def expected : Program → View
  | .early _ =>
    {issued := [0],replies := [(0,.reject (.object 3))],checks := [true],
     history := [.rejection,.report 2]}
  | .invoke c =>
    match c.first with
    | none =>
      {issued := [0],replies := [(0,c.last.reply)],checks := [true,true],
       history := [.compare 0 1,.report 2]}
    | some first =>
      {issued := [0,4],replies := [(0,first.reply),(4,c.last.reply)],checks := [true,true,true,true],
       history := [.yieldValue,.compare 0 2,.compare 4 5,.forward,.report 6]}

def driver (p : Program) : AsyncEdge.Driver Task Actor :=
  {start := start p,next := next p,accept := fun s => decide (view s = expected p)}

def checked (p : Program) : Bool := (driver p).check (expected p).history.length

def Passes (p : Program) := (driver p).Passes

abbrev Execution (p : Program) (s : World) (jobs : List (Async.Job Task)) (t : World) :=
  AsyncEdge.Execution (driver p) s jobs t

theorem before_start {p : Program} {s : Actor} {ops}
    (h : start p = some (s,ops)) : s.history = [] ∧ s.reports = [] := by
  cases p with
  | early =>
    obtain ⟨_,_,_,_,ok⟩ := throws_before_jobs h
    exact ok
  | invoke c =>
    obtain ⟨code,_,h⟩ := AsyncEdge.bind_some h
    cases code with
    | executable code =>
      obtain ⟨first,_,h⟩ := AsyncEdge.bind_some h
      cases first <;> cases eq : c.first <;> rw [eq] at h <;> cases h <;> exact ⟨rfl,rfl⟩
    | _ => cases h

theorem recorded {p : Program} {fresh : Nat} {s t : Actor} {j : Async.Job Task} {ops}
    (h : next p fresh s j = some (t,ops)) : t.history = s.history ++ [j.1] := by
  obtain ⟨_,_,h⟩ := AsyncEdge.bind_some h
  cases h; rfl

variable {p : Program} {s t : World} {jobs : List (Async.Job Task)}

theorem observed (h : Execution p s jobs t) : view t.data = expected p :=
  of_decide_eq_true h.accepted.1

theorem history (h : Execution p s jobs t) : jobs.map Prod.fst = (expected p).history := by
  have path := h.post (fun _ => True) Actor.history Prod.fst
    (fun _ _ h => ⟨trivial,(before_start h).1⟩)
    (fun n _ _ _ _ h _ => ⟨trivial,recorded (fresh := n) h⟩)
  exact path.2.symm.trans (congrArg View.history (observed h))

theorem budget (h : Execution p s jobs t) (n : Nat) :
    (driver p).run n = some t ↔ (expected p).history.length ≤ n := by
  have len := congrArg List.length (history h)
  rw [List.length_map] at len
  rw [h.replay,len]

theorem finished (h : Execution p s jobs t) :
    t.data.queue.delivered.map Prod.fst = t.data.queue.issued ∧ t.data.queue.pending = [] ∧
    t.data.reports = [undef] ∧ t.tasks.queue = [] ∧ t.tasks.unhandled = [] := by
  refine ⟨?_,?_,?_,h.steps.empty,h.accepted.2⟩
  · change (view t.data).replies.map Prod.fst = (view t.data).issued
    rw [observed h]; cases p with
    | early => rfl
    | invoke c => obtain ⟨_,_,_,first,_⟩ := c; cases first <;> rfl
  · change (view t.data).pending = []
    rw [observed h]; cases p with
    | early => rfl
    | invoke c => obtain ⟨_,_,_,first,_⟩ := c; cases first <;> rfl
  · change (view t.data).reports = [undef]
    rw [observed h]; cases p with
    | early => rfl
    | invoke c => obtain ⟨_,_,_,first,_⟩ := c; cases first <;> rfl

theorem check_iff (p : Program) : checked p = true ↔ Passes p := by
  constructor
  · exact AsyncEdge.Driver.checked
  · rintro ⟨s,js,t,h⟩
    have ok := (budget h _).mpr (Nat.le_refl _)
    unfold checked AsyncEdge.Driver.check
    rw [ok]
    exact decide_eq_true h.accepted

end JsProof.Test262.AsyncConstruct
