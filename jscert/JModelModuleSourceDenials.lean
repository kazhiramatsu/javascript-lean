import JModelModuleSourceQueue
import Test262ModuleSourceRefusal

/-!
Three denied imports trigger three host catches, three resumptions and
one report. No host job can resume a later invocation until its own
matching denial has been checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SourceDenials
open Test262 Test262.ModuleSourceRefusal
open ModuleSourceRefusal.Queue (issue error)
open ModuleSourceAwait (completed)
open Flow (Runs)
open Flow.Linear (machine Code store store_read store_write store_iff)
open SourceQueue (update update_eq advance advance_zero advance_step)
variable {t : Timing} {s u : Journal} {n : Nat}

def opening (t : Timing) : Code Journal Unit :=
  (update fun _ => issue {engine := ({} : Engine).alloc} 0 t.first).bind fun _ =>
    update fun j => do return {j with engine := ← j.engine.alloc.subscribe 0 (.done j.engine.fresh)}

theorem opening_iff : Runs machine (opening t) s () u ↔ Queue.start t = some u := by
  rw [store_iff,opening,Flow.Linear.store_then,update_eq,Queue.start]
  cases t.first <;> rfl

def react (t : Timing) (a : Action) (r : Async.Outcome) (j : Journal) : Option Journal := do
  match a with
  | .catchHost i id =>
    guard (r == error i)
    return {j with engine := ← j.engine.settle id completed, caught := j.caught ++ [i]}
  | .resume i =>
    guard (r == completed)
    let v := {j with resumed := j.resumed ++ [i]}
    match i with
    | 0 => issue v 1 t.second
    | 1 => issue v 2 t.third
    | 2 => return {v with engine := ← v.engine.settle 0 completed}
    | _ => none
  | .done id =>
    guard (r == completed)
    return {j with engine := ← j.engine.settle id completed, reports := j.reports + 1}

def next (t : Timing) : Code Journal Unit :=
  .read fun j =>
    match j.engine.queue with
    | [] => .blocked "missing host denial reaction"
    | (a,r) :: tail =>
      .write {j with engine := {j.engine with queue := tail}} (update (react t a r))

theorem next_iff : Runs machine (next t) s () u ↔ Queue.step t s = some u := by
  rw [store_iff,next,store_read,Queue.step]
  cases s.engine.queue with
  | nil => rfl
  | cons j tail =>
    obtain ⟨a,r⟩ := j
    dsimp only
    rw [store_write,update_eq]
    cases a <;> rfl

theorem advance_iff :
    Runs machine (advance (next t) n) s () u ↔ Queue.Steps t n s u := by
  induction n generalizing s with
  | zero =>
    rw [advance_zero]
    exact ⟨fun h => by cases h; exact .stop,fun h => by cases h; rfl⟩
  | succ n ih =>
    rw [advance_step]
    constructor
    · rintro ⟨a,one,tail⟩; exact .next (next_iff.mp one) (ih.mp tail)
    · intro h
      cases h with
      | next one tail => exact ⟨_,next_iff.mpr one,ih.mpr tail⟩

def Session (t : Timing) (s u : Journal) :=
  Runs machine (opening t) {engine := {}} () s ∧ Runs machine (advance (next t) 7) s () u ∧
    u.calls = [0,1,2] ∧ u.caught = [0,1,2] ∧ u.resumed = [0,1,2] ∧ u.reports = 1 ∧
    u.engine.lookup 1 = some (.settled (error 0)) ∧
    u.engine.lookup 4 = some (.settled (error 1)) ∧
    u.engine.lookup 6 = some (.settled (error 2)) ∧
    u.engine.lookup 0 = some (.settled completed) ∧ u.engine.queue = [] ∧ u.engine.unhandled = []

theorem session_iff : (∃ s u, Session t s u) ↔ Queue.Success t := by
  constructor
  · rintro ⟨a,b,start,ran,calls,caught,resumed,report,x,y,z,done,none⟩
    exact ⟨a,b,opening_iff.mp start,advance_iff.mp ran,calls,caught,resumed,
      report,⟨x,y,z⟩,done,none⟩
  · rintro ⟨a,b,start,ran,seen⟩
    exact ⟨a,b,opening_iff.mpr start,advance_iff.mpr ran,seen.invoked,seen.handled,
      seen.resumed,seen.reported,seen.arguments.1,seen.arguments.2.1,seen.arguments.2.2,
      seen.done,seen.empty⟩

end JsProof.JSCert.Registered.SourceDenials
