import Test262AsyncDelegateAwait
import Test262AsyncDelegateClass

/-!
Keep the synchronous prefix, a possible deferred then call, and the
await continuation in separate snapshots. A deferred event is committed
only by the matching native queue step. The class graph never aliases
a writable iterator object.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncDelegate

inductive Status where
  | suspendedStart
  | executing
  | suspendedYield
  | completed
  deriving DecidableEq

def Answer.status : Answer → Status
  | .failed _ => .completed
  | .yielded _ => .suspendedYield

structure Frame where
  selected : Selection
  count : Nat
  status : Status

def enter (f : Frame) : Option Frame := do
  guard (f.status = .suspendedStart)
  return {f with count := f.count+1, status := .executing}

def recheck (form : Form) (subjects : List Nat) : Bool :=
  match form with
  | .classMethod _ static true =>
    let h := Classes.putSlot (classHeap static true) ⟨brand static,0,"gen"⟩ (.method 3)
    subjects.all (noPublicKey h)
  | _ => subjects.isEmpty

theorem checked_again (form : Form) : recheck form form.selection.checked = true := by
  cases form with
  | classMethod _ s h => cases s <;> cases h <;> rfl
  | _ => rfl

structure Origin where
  running : Frame
  mode : Motion
  sync : Store

def activate (p : Program) : Option Origin := do
  let closure ← select p.form
  let active ← enter ⟨closure,0,.suspendedStart⟩
  let (mode,h) ← start p.setup
  return ⟨active,mode,h⟩

theorem activation {p : Program} {o : Origin} (h : activate p = some o) :
    o.running = ⟨p.form.selection,1,.executing⟩ ∧
    start p.setup = some (o.mode,o.sync) ∧
    recheck p.form o.running.selected.checked = true := by
  rw [activate,selected] at h
  change (start p.setup >>= fun step =>
    some (Origin.mk ⟨p.form.selection,1,.executing⟩ step.1 step.2)) = some o at h
  obtain ⟨⟨m,w⟩,run,known⟩ := AsyncEdge.bind_some h
  cases known
  exact ⟨rfl,run,checked_again _⟩

inductive Delay where
  | none
  | awaiting (input : Ready)
  | assimilating (fn : Nat) (input : Ready)
  deriving DecidableEq

structure Process where
  delay : Delay
  beforeResume : Store
  answer : Answer
  final : Store

def advance (q : Setup) (o : Origin) : Option Process := do
  match o.mode with
  | .immediate e => return ⟨.none,o.sync,.failed e,o.sync⟩
  | .queued r =>
    let (a,t) ← resume q o.sync r
    return ⟨.awaiting r,o.sync,a,t⟩
  | .deferred fn =>
    let (ready,u) ← thenJob q o.sync fn
    let (a,t) ← resume q u ready
    return ⟨.assimilating fn ready,u,a,t⟩

inductive Advanced (q : Setup) (o : Origin) : Process → Prop where
  | immediate {e} : o.mode = .immediate e →
    Advanced q o ⟨.none,o.sync,.failed e,o.sync⟩
  | awaiting {r a t} : o.mode = .queued r → resume q o.sync r = some (a,t) →
    Advanced q o ⟨.awaiting r,o.sync,a,t⟩
  | deferred {fn ready u a t} : o.mode = .deferred fn →
    thenJob q o.sync fn = some (ready,u) → resume q u ready = some (a,t) →
    Advanced q o ⟨.assimilating fn ready,u,a,t⟩

theorem advanced_iff {q : Setup} {o : Origin} {t : Process} :
    advance q o = some t ↔ Advanced q o t := by
  unfold advance
  constructor
  · intro h
    cases mode : o.mode with
    | immediate => rw [mode] at h; cases h; exact .immediate mode
    | queued =>
      rw [mode] at h
      obtain ⟨⟨a,u⟩,waited,last⟩ := AsyncEdge.bind_some h
      cases last
      exact .awaiting mode waited
    | deferred =>
      rw [mode] at h
      obtain ⟨⟨r,u⟩,issued,next⟩ := AsyncEdge.bind_some h
      obtain ⟨⟨a,v⟩,waited,last⟩ := AsyncEdge.bind_some next
      cases last
      exact .deferred mode issued waited
  · intro h
    cases h with
    | immediate mode => rw [mode]; rfl
    | awaiting mode waited => rw [mode]; dsimp only; rw [waited]; rfl
    | deferred mode issued waited =>
      rw [mode]
      dsimp only
      rw [issued]
      dsimp only [Bind.bind,Option.bind]
      rw [waited]
      rfl

theorem deferred_failure {q : Setup} {o : Origin} {t : Process} {fn : Nat}
    (h : Advanced q o t) (mode : o.mode = .deferred fn) :
    ∃ e, t.delay = .assimilating fn (.rejected e) ∧
      t.answer = .failed e ∧ t.final = t.beforeResume := by
  cases h with
  | immediate h | awaiting h => cases mode.symm.trans h
  | deferred h invoked waited =>
    cases Motion.deferred.inj (h.symm.trans mode)
    unfold thenJob at invoked
    obtain ⟨e,_,done⟩ := AsyncEdge.bind_some invoked
    cases done
    cases waited
    exact ⟨e,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncDelegate
