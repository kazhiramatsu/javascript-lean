import FlowAsyncFromSlots

/-! A request owns a single active result. Every operation adds one
event. A pause stores the unexecuted suffix and returns immediately.
Completion publishes the answer and releases the active identifier. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FromSyncComposition
open AsyncFromSync (Machine Message Job Request Event Wait Step)
open Flow.Linear (Code effect store fetch insist sequence store_bind store_then store_fetch
  store_read store_write store_test update_eq modify_eq)
variable {K S : Type}

def release (id : Nat) (r : AsyncFromSync.Result) : Command K S :=
  .read fun s =>
    (settle id (r.outcome id)).bind fun _ =>
      Flow.Linear.modify fun t => {t with
        active := none
        phase := r.phase
        log := s.log ++ [.settle id r]
        answers := s.answers ++ [(id,r)]}

def drive (id : Nat) (r : AsyncFromSync.Result) : List Event → Command K S
  | [] => release id r
  | e :: rest => .read fun s =>
    .write {s with log := s.log ++ [.operation e]}
      (match e with
       | .pause w => pause id w ⟨rest,r⟩
       | _ => drive id r rest)

theorem drive_eq (id : Nat) (r : AsyncFromSync.Result) (events : List Event)
    (s : Machine K S) :
    store (drive id r events) s = AsyncFromSync.drive id r s events := by
  induction events generalizing s with
  | nil =>
    rw [drive,release,store_read,store_then,settle_eq,AsyncFromSync.drive]
    cases s.settle id (r.outcome id) <;> rfl
  | cons e rest ih =>
    cases e with
    | pause => exact pause_eq _ _ _ _
    | _ => exact ih _

def submit (q : Request) (step : Step) : Plan K S Nat :=
  .read fun s => insist s.active.isNone <|
    allocate.bind fun id => .read fun t =>
      .write {t with active := some id, log := s.log ++ [.submit id q]} <|
        (drive id step.result step.events).bind fun _ => .done id

def request (g : AsyncFromSync.Generator) (q : Request) : Plan K S Nat :=
  .read fun s => submit q (AsyncFromSync.advance g s.phase q)

theorem submit_eq (s : Machine K S) (q : Request) (step : Step) :
    effect (submit q step) s = s.submit q step := by
  rw [submit,effect,Flow.Linear.test,sequence,allocate_eq,Machine.submit]
  cases s.active.isNone with
  | false => rfl
  | true =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [effect,effect,Flow.Linear.resume,drive_eq]
    rfl

theorem request_eq (s : Machine K S) (g : AsyncFromSync.Generator) (q : Request) :
    effect (request g q) s = s.request g q := submit_eq ..

theorem idle {s t : Machine K S} {id : Nat} {q : Request} {step : Step}
    (h : Flow.Runs Flow.Linear.machine (submit q step) s id t) :
    s.active = none ∧ id = s.tasks.fresh := by
  rw [Flow.Linear.runs_iff,submit_eq,Machine.submit] at h
  cases hit : s.active with
  | some => rw [hit] at h; contradiction
  | none =>
    rw [hit] at h
    dsimp only at h
    generalize AsyncFromSync.drive _ _ _ _ = store at h
    cases store with
    | none => contradiction
    | some => cases h; exact ⟨rfl,rfl⟩

def resume (id src : Nat) (w : Wait) (tail : Step) (r : Async.Outcome) : Command K S :=
  .read fun s =>
    if s.active = some id then
      if r = w.outcome src then drive id tail.result tail.events
      else .blocked "wrong delivered value"
    else .blocked "wrong request"

theorem resume_eq (s : Machine K S) (id src : Nat) (w : Wait) (tail : Step) (r : Async.Outcome) :
    store (resume id src w tail r) s = s.resume id src w tail r := by
  rw [resume,store_read]
  by_cases active : s.active = some id
  · rw [ite_eq_left active]
    by_cases equals : r = w.outcome src
    · subst r
      rw [ite_eq_left rfl,drive_eq,AsyncFromSync.resume_matches s id src w tail active]
    · rw [ite_eq_right equals,Machine.resume]
      have yes : (guard (s.active = some id) : Option Unit) = some () := by
        rw [guard,ite_eq_left active]; rfl
      rw [yes]
      change _ = ((guard (r = w.outcome src) : Option Unit) >>= _)
      rw [guard,ite_eq_right equals]; rfl
  · rw [ite_eq_right active,AsyncFromSync.no_cross_resume s id src w tail r active]
    rfl

theorem accepted {s t : Machine K S} {id src : Nat} {w : Wait} {tail : Step} {r : Async.Outcome}
    (h : Flow.Runs Flow.Linear.machine (resume id src w tail r) s () t) :
    s.active = some id ∧ r = w.outcome src ∧
      Flow.Runs Flow.Linear.machine (drive id tail.result tail.events) s () t := by
  rw [resume,Flow.Runs.read_iff] at h
  split at h
  · rename_i active
    split at h
    · rename_i same; exact ⟨active,same,h⟩
    · cases h
  · cases h

end JsProof.Test262.FromSyncComposition
