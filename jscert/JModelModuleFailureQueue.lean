import FlowLinear
import Test262ModuleFailure

/-!
Dispatch rejected dynamic imports, including a missing source and a
later wrapper import. The saved object is the one delivered by the
queue. The continuation must leave exactly the final completion job
and no unhandled rejections. All identities are arbitrary naturals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.FailureQueue
open Test262 Test262.ModuleFailure
open Flow.Linear (effect machine fetch)
open Flow (Runs)

abbrev Code := Flow.Linear.Code ModuleFailure.State

def allocate (k : Reaction) : Code Nat :=
  .read fun s => fetch (s.alloc.subscribe s.fresh k) fun t =>
    .write t (.done s.fresh)

def resolve (i : Nat) (out : Async.Outcome) : Code Unit :=
  .read fun s => fetch (s.settle i out) fun t => .write t (.done ())

def capture (missing : Bool) : Code Nat :=
  .read fun s =>
    match s.queue with
    | [(.save,.rejected (.object id))] =>
      if missing then .blocked "expected a missing-module reaction"
      else .write {s with queue := []} (.done id)
    | [(.rejected,.rejected (.object id))] =>
      if missing && s.unhandled.isEmpty then .write {s with queue := []} (.done id)
      else .blocked "unhandled or misplaced module rejection"
    | _ => .blocked "wrong rejection payload"

def resume : Code Unit :=
  .read fun s =>
    match s.queue with
    | [(.resume,.fulfilled (.scalar .undef))] =>
      if s.unhandled.isEmpty then .write {s with queue := []} (.done ())
      else .blocked "unhandled rejection"
    | _ => .blocked "unexpected resume reaction"

def catchImport (id : Nat) : Code Nat :=
  (allocate .complete).bind fun _ =>
  (allocate .save).bind fun first =>
  (allocate .resume).bind fun next =>
  (resolve first (.rejected (.object id))).bind fun _ =>
  (capture false).bind fun saved =>
  (resolve next Jobs.completed).bind fun _ =>
  resume.bind fun _ => .done saved

def missingImport (id : Nat) : Code Nat :=
  (allocate .complete).bind fun _ =>
  (allocate .rejected).bind fun waiting =>
  (resolve waiting (.rejected (.object id))).bind fun _ =>
  capture true

def forward (id : Nat) : Code Nat :=
  (allocate .forward).bind fun waiting =>
  (resolve waiting (.fulfilled (.object id))).bind fun _ =>
  .read fun s => match s.queue with
    | [(.forward,.fulfilled (.object value))] =>
      if s.unhandled.isEmpty then .write {s with queue := []} (.done value)
      else .blocked "unhandled wrapper rejection"
    | _ => .blocked "unexpected namespace reaction"

def complete : Code Unit :=
  (resolve 0 Jobs.completed).bind fun _ =>
  .read fun s => match s.queue with
    | [(.complete,.fulfilled (.scalar .undef))] =>
      if s.unhandled.isEmpty then .done () else .blocked "uncaught transfer"
    | _ => .blocked "missing completion reaction"

def Final (s : ModuleFailure.State) :=
  ∃ u, Runs machine complete s () u ∧ u.queue = [(.complete,Jobs.completed)] ∧ u.unhandled = []

theorem caught (id : Nat) : effect (catchImport id) {} = Jobs.caught id := by rfl

theorem missing (id : Nat) : effect (missingImport id) {} = Jobs.missing id := by rfl

theorem forward_eq (id : Nat) (s : ModuleFailure.State) :
    effect (forward id) s = Jobs.forward s id := by
  simp only [forward,Flow.Linear.sequence,allocate,resolve,effect,Flow.Linear.lookup,
    Jobs.forward,Option.bind_eq_bind]
  cases s.alloc.subscribe s.fresh .forward with
  | none => rfl
  | some a =>
    simp only [Option.bind_some]
    cases a.settle s.fresh (.fulfilled (.object id)) with
    | none => rfl
    | some b =>
      simp only [Option.bind_some]
      split
      next value shape =>
        rw [shape]
        split
        next yes => simp [guard,yes,effect]
        next no => simp [guard,no,effect]; rfl
      next fail =>
        split
        next _ same => exact False.elim (fail _ same)
        next => rfl

theorem complete_iff {s : ModuleFailure.State} : Final s ↔ Jobs.finish s = true := by
  simp only [Final,Flow.Linear.runs_iff,complete,Flow.Linear.sequence,resolve,effect,
    Flow.Linear.lookup,Jobs.finish,Id.run,pure,Option.bind_eq_bind]
  cases s.settle 0 Jobs.completed with
  | none => simp
  | some u =>
    simp only [Option.bind_some]
    split
    next match_ =>
      cases empty : u.unhandled with
      | nil => simp [effect,match_,Jobs.completed,empty]
      | cons => simp [effect,match_]
    next => simp [effect]

theorem check_iff {x : Code Nat} {jobs : Option (Nat × ModuleFailure.State)} {id}
    (eq : effect x {} = jobs) :
    (∃ s, Runs machine x {} id s ∧ Final s) ↔
      jobs.map (fun r => (r.1,Jobs.finish r.2)) = some (id,true) := by
  simp only [Flow.Linear.runs_iff,complete_iff,eq]
  constructor
  · rintro ⟨s,ran,done⟩; rw [ran]; simp [done]
  · intro h
    cases jobs with
    | none => contradiction
    | some r =>
      obtain ⟨i,s⟩ := r
      obtain ⟨rfl,done⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨s,rfl,done⟩

theorem wrapper_iff {id next : Nat} :
    (∃ s u, Runs machine (catchImport id) {} id s ∧
      Runs machine (forward next) s next u ∧ Final u) ↔
    (do let (err,s) ← Jobs.caught id
        let (ns,t) ← Jobs.forward s next
        return (err,ns,Jobs.finish t)) = some (id,next,true) := by
  simp only [Flow.Linear.runs_iff,complete_iff,caught,forward_eq]
  constructor
  · rintro ⟨s,t,first,second,quiet⟩
    rw [first]
    simp only [Option.bind_eq_bind,Option.bind_some,second,quiet]
    rfl
  · intro h
    obtain ⟨⟨a,s⟩,first,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨⟨b,t⟩,second,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨same,rest⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨other,quiet⟩ := Prod.mk.inj rest
    change a = id at same
    change b = next at other
    rw [same] at first
    rw [other] at second
    exact ⟨s,t,first,second,quiet⟩

theorem early (id : Nat) : ∃ s, Runs machine (catchImport id) {} id s ∧ Final s := by
  exact ⟨_,Flow.Linear.runs_iff.mpr rfl,_,Flow.Linear.runs_iff.mpr rfl,rfl,rfl⟩

theorem late (id next : Nat) : ∃ s u, Runs machine (catchImport id) {} id s ∧
    Runs machine (forward next) s next u ∧ Final u := by
  exact ⟨_,_,Flow.Linear.runs_iff.mpr rfl,Flow.Linear.runs_iff.mpr rfl,_,
    Flow.Linear.runs_iff.mpr rfl,rfl,rfl⟩

theorem absent (id : Nat) : ∃ s, Runs machine (missingImport id) {} id s ∧ Final s := by
  exact ⟨_,Flow.Linear.runs_iff.mpr rfl,_,Flow.Linear.runs_iff.mpr rfl,rfl,rfl⟩

end JsProof.JSCert.Registered.FailureQueue
