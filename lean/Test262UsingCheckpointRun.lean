import Test262UsingCheckpointBoundary

/-!
Two async activations and an optional await-only disposal. The caller's cell changes immediately after the nested invocation returns a promise. A suspended callee resumes against the changed cell. An exit without a wait writes its last observation before the caller can run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingCheckpoint
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Event where
  | dispose
  | caller
  | done
  | marker
  deriving Repr, DecidableEq

def fulfilled : Async.Outcome := .fulfilled (.scalar .undef)

structure State where
  jobs : Async.State Event := {}
  suspended : Option Resources.Cursor := none
  same : Bool := true
  recorded : List Bool := []
  assertions : Option (List Bool) := none
  events : List Event := []
  finished : Bool := false

def State.save (s : State) := {s with recorded:=s.recorded ++ [s.same]}

def State.ok (i : Nat) (s : State) : Option State := do
  return {s with jobs:=← s.jobs.settle i fulfilled}

def State.listen (i : Nat) (e : Event) (s : State) : Option State := do
  return {s with jobs:=← s.jobs.subscribe i e}

def State.reserve (s : State) := {s with jobs:=s.jobs.alloc}

def callee (exit : Exit) (s : State) : Option State := do
  let t := s.save.save
  let t := match exit with
    | .fall => t.save
    | .jump _ => t
  let r : Resources.Pending V := .ok .undef
  match Resources.next ⟨entries exit,r,false,false⟩ with
  | .wait cursor =>
    let .fall := exit | none
    let i := t.jobs.fresh
    let t := {t with suspended:=some cursor}
    (← t.reserve.ok i).listen i .dispose
  | .done (.ok (.primitive .undef)) =>
    let () ← resolve exit
    t.save.ok 1
  | _ => none

def start (exit : Exit) (before after : Bool) : Option State := do
  let s : State := {same:=before}
  let t ← callee exit s.reserve.reserve
  let u ← ({t with same:=after} : State).listen 1 .caller
  u.listen 0 .done

def step (s : State) : Option State := do
  let (task,outcome)::rest := s.jobs.queue | none
  guard (outcome = fulfilled && !s.finished)
  let u := {s with jobs:={s.jobs with queue:=rest},events:=s.events ++ [task]}
  match task with
  | .dispose => do
    let some cursor := u.suspended | none
    let .done (.ok (.primitive .undef)) := Resources.next cursor | none
    ({u.save with suspended:=none} : State).ok 1
  | .caller => ({u with assertions:=some u.recorded} : State).ok 0
  | .done => return {u with finished:=true}
  | .marker => return u

inductive Runs : Nat → State → State → Prop where
  | last (h : s.jobs.queue = []) : Runs 0 s s
  | more (go : step s = some u) (tail : Runs n u t) : Runs (n+1) s t

def expected (early before after : Bool) :=
  if early then [before,before,before] else [before,before,before,after]

def schedule (early : Bool) : List Event :=
  if early then [.caller,.done] else [.dispose,.caller,.done]

theorem semantic (early before after : Bool) :
    let exit := if early then Exit.jump "outer" else .fall
    ∃ s t, start exit before after = some s ∧
      s.same = after ∧ s.jobs.queue = [(if early then Event.caller else .dispose,fulfilled)] ∧
      Runs (schedule early).length s t ∧ t.events = schedule early ∧
      t.assertions = some (expected early before after) ∧ t.finished = true ∧ t.suspended = none ∧
      t.jobs.queue = [] ∧ t.jobs.unhandled = [] := by
  cases early
  · exact ⟨_,_,rfl,rfl,rfl,.more rfl (.more rfl (.more rfl (.last rfl))),rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨_,_,rfl,rfl,rfl,.more rfl (.more rfl (.last rfl)),rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- In a separate realm, after the helper installs its final observer,
insert a reaction to a freshly fulfilled promise. This is the sole
extra job in the observation pass. -/
def instrument (early : Bool) : Option State := do
  let t ← start (if early then .jump "outer" else .fall) true false
  let i := t.jobs.fresh
  (← t.reserve.ok i).listen i .marker

def relative (early : Bool) : List Event :=
  if early then [.caller,.marker,.done] else [.dispose,.marker,.caller,.done]

theorem instrumented (early : Bool) :
    ∃ s t, instrument early = some s ∧ Runs (relative early).length s t ∧
      t.events = relative early ∧ t.assertions = some (expected early true false) ∧
      t.finished = true ∧ t.jobs.queue = [] ∧ t.jobs.unhandled = [] := by
  cases early
  · exact ⟨_,_,rfl,.more rfl (.more rfl (.more rfl (.more rfl (.last rfl)))),
      rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨_,_,rfl,.more rfl (.more rfl (.more rfl (.last rfl))),rfl,rfl,rfl,rfl,rfl⟩

def verify (p : Program) : Bool := decide (p.expected = expected p.early true false)

structure Passed (p : Program) : Prop where
  exit : ∀ {S} (l : Resources.Lookup S) h, leaveBlock l h p.exit =
      some (p.exit,entries p.exit,h)
  control : ∃ s t, instrument p.early = some s ∧ Runs (relative p.early).length s t ∧
      t.events = relative p.early ∧ t.assertions = some (expected p.early true false) ∧
      t.finished = true ∧ t.jobs.queue = [] ∧ t.jobs.unhandled = []
  flow : ∃ s t, start p.exit true false = some s ∧
      Runs (schedule p.early).length s t ∧ t.events = schedule p.early ∧
      t.assertions = some p.expected ∧ t.finished = true ∧ t.suspended = none ∧
      t.jobs.queue = [] ∧ t.jobs.unhandled = []

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,decide_eq_true_eq] at ok
  obtain ⟨s,t,go,_,_,trace,history,marks,done,live,queued,clean⟩ := semantic p.early true false
  exact ⟨fun {_} => balanced p.exit,instrumented p.early,s,t,go,trace,history,marks.trans (congrArg some ok.symm),
    done,live,queued,clean⟩

end JsProof.Test262.UsingCheckpoint
