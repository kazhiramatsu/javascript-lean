import Test262AsyncPromiseOrderQueue

/-!
A pending loser is permitted only on a race that already has its
actual winning outcome. Both the original subscription and its untouched
derived promise must still be present. Unresolved client reactions and
an empty race cannot produce a certificate. Require a fulfilled $DONE
reaction to exclude prints produced by forwarding a falsy rejection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseOrder
open PromiseMethod (Tag Pair)
open Async (Outcome)

def kind (l : Listener) : Tag → Bool
  | .reaction cap (.thenPair .absent .absent) => l.cap == cap
  | _ => false

def delivered (s : State) (l : Listener) : Bool :=
  match s.world.tasks.lookup l.source,s.world.tasks.lookup l.cap.dest with
  | some (.settled r),some (.settled _) =>
    s.entries.any (fun e => e.listener.cap == l.cap && e.arg == r)
  | _,_ => false

def waiting (s : State) (l : Listener) : Bool :=
  match l.route,s.world.tasks.lookup l.source,s.world.tasks.lookup l.cap.dest with
  | .element g _,some (.pending ks),some (.pending []) =>
    g.op == .race && agrees s g && ks.any (kind l) &&
    !s.entries.any (fun e => e.listener.cap == l.cap)
  | _,_,_ => false

def allowed (s : State) (i : Nat) : Bool :=
  match s.world.tasks.lookup i with
  | some (.settled _) => true
  | some (.pending _) => s.listeners.any fun l =>
    (i == l.source || i == l.cap.dest) && waiting s l
  | none => false

def completed (s : State) (l : Listener) : Bool := delivered s l || waiting s l

def State.progress (s : State) : Bool :=
  !s.groups.isEmpty && s.groups.all (agrees s) && s.listeners.all (completed s) &&
    (List.range s.world.tasks.fresh).all (allowed s)

def Entry.chosen (e : Entry) : Option Handler :=
  match e.listener.route with
  | .client link => some (link.choose e.arg)
  | .element _ _ => none

def Entry.notice (e : Entry) : Bool :=
  match e.chosen with
  | some .done => e.arg == Async.unitResult
  | _ => false

def checkedSequence : List Command → Bool
  | [] | .fail::_ => false
  | .returnSequence::_ | .assert .sequence::_ => true
  | _::rest => checkedSequence rest

def checkedArray : List Command → Bool
  | [] | .fail::_ | .returnSequence::_ => false
  | .assert (.compare _)::_ => true
  | _::rest => checkedArray rest

def Entry.probes (p : List Command → Bool) (e : Entry) : Bool :=
  match e.chosen with
  | some (.code code) => p code
  | _ => false

def State.hostOK (s : State) : Bool :=
  s.world.tasks.queue.isEmpty && s.world.tasks.unhandled.isEmpty &&
    s.world.host.checks && s.world.host.reports == [Async.undef] && s.entries.any Entry.notice

def File.complete (f : File) (s : State) : Bool :=
  s.progress && s.hostOK && !s.world.sequence.isEmpty &&
    PromiseMethod.successive 0 s.world.sequence &&
    s.entries.any (Entry.probes checkedSequence) &&
    s.entries.any (Entry.probes checkedArray) == f.compare

def File.Success (f : File) (last : State) : Prop :=
  f.Execution last ∧ f.complete last = true

def File.check (f : File) := f.run.any f.complete

theorem File.check_iff (f : File) : f.check = true ↔ ∃ t, f.Success t := by
  unfold check
  constructor
  · intro ok
    cases run : f.run with
    | none => rw [run] at ok; cases ok
    | some t =>
      rw [run] at ok
      exact ⟨t,(f.run_iff t).mp run,ok⟩
  · rintro ⟨t,run,ok⟩
    rw [(f.run_iff t).mpr run]
    exact ok

end JsProof.Test262.AsyncPromiseOrder
