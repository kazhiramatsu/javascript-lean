import Test262AsyncPromiseInputsRun

/-!
Reread all asserted results at the cut after the last job. The ordinary profile checks that every slot has settled and every listener has been delivered. Only an empty race may leave its two reaction links dormant. A separate positive host notification is mandatory.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInputs
open Async (Outcome)
open AsyncPromiseOrder (State Entry)
open PromiseMethod (Pair)

def resultAt (s : State) (id : Nat) : Option Outcome :=
  match s.world.tasks.lookup id with
  | some (.settled r) => some r
  | _ => none

def agrees (s : State) (r : Outcome) : Origin → Bool
  | .array identity g =>
    !(g.value.same identity) && decide (AsyncPromiseOrder.expected g (s.rows g) = some r)
  | .abrupt _ ex => decide (r = .rejected ex.value)

def confirms (o : Origin) (s : State) (r : Outcome) (a : Assertion) :=
  decide (inspect o s r a.probe = some true)

def witnessed (c : Context) (s : State) (r : Outcome) : Bool :=
  s.entries.any (fun e => e.listener.cap == c.watcher && e.arg == r)

def observed (c : Context) (s : State) (rejection : Bool) (tests : List Assertion) : Bool :=
  match resultAt s c.origin.cap.dest with
  | none => false
  | some r =>
    agrees s r c.origin && r.isRejection == rejection && witnessed c s r &&
    !tests.isEmpty && tests.all (confirms c.origin s r) &&
    decide (resultAt s c.watcher.dest = some Async.unitResult) &&
    (List.range s.world.tasks.fresh).all (fun i => (resultAt s i).isSome) &&
    s.listeners.all (AsyncPromiseOrder.delivered s)

def tagged (child : Pair) : PromiseMethod.Tag → Bool
  | .reaction cap (.thenPair .absent .absent) => decide (cap = child)
  | _ => false

def waiting (s : State) (id : Nat) (child : Pair) : Bool :=
  match s.world.tasks.lookup id with
  | some (.pending [k]) => tagged child k
  | _ => false

def leaf (s : State) (id : Nat) : Bool :=
  match s.world.tasks.lookup id with
  | some (.pending []) => true
  | _ => false

def noInput (s : State) : Origin → Bool
  | .array _ g => g.op == .race && g.count == 0 && (s.rows g).isEmpty
  | .abrupt .. => false

def related (c : Context) (i : Nat) : Bool :=
  i == c.origin.cap.dest || i == c.watcher.dest || i == c.child.dest

def pending (c : Context) (s : State) : Bool :=
  noInput s c.origin &&
  waiting s c.origin.cap.dest c.watcher &&
  waiting s c.watcher.dest c.child &&
  leaf s c.child.dest &&
  (List.range s.world.tasks.fresh).all (fun i => related c i || (resultAt s i).isSome) &&
  s.entries.all (fun e => !related c e.listener.cap.dest)

def accepted (c : Context) (s : State) : Client → Bool
  | .inspect rejection tests _ _ => observed c s rejection tests
  | .pending => pending c s

def File.complete (f : File) (last : Snapshot) : Bool :=
  let s := last.state
  accepted last.context s f.client &&
  s.world.host.reports == [Async.undef] &&
  (f.client.direct || s.entries.any Entry.notice) &&
  decide (s.world.verdict = .complete)

def File.Success (f : File) (last : Snapshot) : Prop :=
  f.Execution last ∧ f.complete last = true

def File.check (f : File) := f.run.any f.complete

theorem File.check_iff (f : File) : f.check = true ↔ ∃ last, f.Success last := by
  unfold check
  constructor
  · intro h
    cases run : f.run with
    | none => rw [run] at h; cases h
    | some last =>
      rw [run] at h
      exact ⟨last,(f.run_iff last).mp run,h⟩
  · rintro ⟨last,run,h⟩
    rw [(f.run_iff last).mpr run]
    exact h

end JsProof.Test262.AsyncPromiseInputs
