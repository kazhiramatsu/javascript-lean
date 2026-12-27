import Test262GeneratorControl
import Test262GeneratorControlCompose

/-!
Generic pending-completion and reentry laws. A fresh result has ordinary writable descriptors. An uncaught exception completes its generator. No subsequent driver operation can put a completed generator back into a suspended state.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorControl
open Values Objects

variable {χ S : Type}

def delayed (pending : Exit) (q : Request) : Flow χ :=
  (Flow.stop (injected q)).cleanup pending

theorem saved_at_yield (v : V) (pending : Exit) :
    (Flow.stop pending : Flow χ).protect none (.yieldValue v) =
      .pause v (delayed pending) := by
  cases pending <;> rfl

theorem saved_normal (pending : Exit) (v : V) :
    (delayed pending ⟨.next,v⟩ : Flow χ) = .stop pending := rfl

theorem saved_return (pending : Exit) (v : V) :
    (delayed pending ⟨.leave,v⟩ : Flow χ) = .stop (.returned v) := rfl

theorem saved_throw (pending : Exit) (v : V) :
    (delayed pending ⟨.raise,v⟩ : Flow χ) = .stop (.thrown v) := rfl

theorem protected_yield (h : S) (f : Host χ S) (v : V) (pending : Exit) :
    drive f ((Flow.stop pending).protect none (.yieldValue v)) h =
      some ⟨.suspended v (delayed pending),h,[]⟩ := by
  rw [saved_at_yield]; rfl

theorem caught_yield (e : V) (recover : V → Flow χ) (cleanup : Flow χ) :
    (Flow.stop (.thrown e)).protect (some recover) cleanup =
      (recover e).onExit cleanup.cleanup := rfl

theorem rethrow_after_cleanup (e : V) :
    (Flow.stop (.thrown e) : Flow χ).protect none (.stop .normal) =
      .stop (.thrown e) := rfl

theorem skip_handler (v : V) (recover : V → Flow χ) :
    (Flow.stop (.returned v)).protect (some recover) (.stop .normal) =
      .stop (.returned v) := rfl

theorem cleanup_wins (x y : V) :
    (Flow.stop (.returned x) : Flow χ).protect none (.stop (.returned y)) =
      .stop (.returned y) := rfl

theorem pending_reference (base value : V) (k : String) :
    resumeAssignment base k ⟨.next,value⟩ =
      .perform (.write base k value) (fun _ => .stop .normal) ∧
    resumeAssignment base k ⟨.leave,value⟩ = .stop (.returned value) ∧
    resumeAssignment base k ⟨.raise,value⟩ = .stop (.thrown value) :=
  ⟨rfl,rfl,rfl⟩

theorem abrupt_no_write (h : Memory) (k : String) (obj v : V) :
    drive host (resumeAssignment obj k ⟨.leave,v⟩) h =
      some ⟨.stopped (.returned v),h,[]⟩ ∧
    drive host (resumeAssignment obj k ⟨.raise,v⟩) h =
      some ⟨.stopped (.thrown v),h,[]⟩ :=
  ⟨rfl,rfl⟩

theorem normal_write {h t : Memory} {i k v} (ok : h.write i k v = some t) :
    drive host (resumeAssignment (.object i) k ⟨.next,v⟩) h =
      some ⟨.stopped .normal,t,[(.write (.object i) k v,.undef)]⟩ := by
  have did : host h (.write (.object i) k v) = some (.undef,t) := by
    rw [host]; exact repack ok rfl
  exact Trace.run (Trace.step (k := fun _ => .stop .normal) did Trace.stop)

theorem property_frame {h t : Memory} {i k v} (ok : h.write i k v = some t) :
    ∃ before after, h.heap.node i = some before ∧ t.heap.node i = some after ∧
      Objects.Properties.Applied before (key k) {value := some v} after ∧
      ∀ j, j ≠ i → t.heap.node j = h.heap.node j := by
  rw [Memory.write] at ok
  obtain ⟨_,_,ok⟩ := YieldDelegate.unpack ok
  obtain ⟨o,hit,ok⟩ := YieldDelegate.unpack ok
  obtain ⟨d,_,ok⟩ := YieldDelegate.unpack ok
  cases d with
  | accessor => cases ok
  | data _ writable _ _ =>
    cases writable with
    | false => cases ok
    | true =>
      obtain ⟨next,defined,ok⟩ := YieldDelegate.unpack ok
      cases ok
      exact ⟨o,next,hit,Heap.node_setNode hit next,Objects.Properties.define_iff.mp defined,
        fun _ ne => Heap.node_setNode_other h.heap ne next⟩

theorem reentry {h : Memory} {env x} (active : h.sameGenerator env x = true) (q : Request) :
    host h (.reenter env x q) = some (h.error "TypeError") := by
  rw [host]; exact repack (entrust active) rfl

theorem caught_error (h : Memory) :
    (h.error "TypeError").2.caught (h.error "TypeError").1 "TypeError" = true := by
  let i := (h.heap.allocate {}).1
  change (((i,"TypeError") :: h.failures).find? (fun e => e.1 == i)).any
      (fun e => e.2 == "TypeError") = true
  rw [List.find?_cons]
  have same : (i == i) = true := Nat.beq_refl i
  dsimp only
  rw [same]; rfl

theorem fresh_result (h : Memory) (v : V) (done : Bool) :
    h.heap.node (h.object (resultObject v done)).1 = none ∧
    (h.object (resultObject v done)).2.heap.node (h.object (resultObject v done)).1 =
      some (resultObject v done) :=
  ⟨h.heap.allocate_fresh (resultObject v done),h.heap.node_allocate (resultObject v done)⟩

theorem value_descriptor (v : V) (done : Bool) :
    (resultObject v done).own (key "value") = some (.fresh v) := rfl

theorem done_descriptor (v : V) (done : Bool) :
    (resultObject v done).own (key "done") = some (.fresh (.primitive (.flag done))) := rfl

theorem start_behavior (b : Block) (v : V) :
    Status.start.continueWith b ⟨.next,v⟩ = b.compile [] ∧
    Status.start.continueWith b ⟨.leave,v⟩ = .stop (.returned v) ∧
    Status.start.continueWith b ⟨.raise,v⟩ = .stop (.thrown v) :=
  ⟨rfl,rfl,rfl⟩

theorem Invoked.uncaught {s q o t e} (call : Invoked s q (o,t)) (uncaught : o.output = .thrown e) :
    t.status = .completed := by
  obtain ⟨_,_,_,r,_,_,eq⟩ := call
  cases r with
  | mk result h events =>
    cases result with
    | suspended => cases eq; cases uncaught
    | stopped outcome =>
      cases outcome <;> cases eq <;> first | rfl | cases uncaught

theorem Invoked.permanent {s q o t} (call : Invoked s q (o,t)) (done : s.status = .completed) :
    t.status = .completed := by
  obtain ⟨_,v,_,_,_,trace,eq⟩ := call
  rw [done,Status.continueWith] at trace
  cases trace
  cases kind : injected ⟨q.method,v⟩ with
  | normal =>
    unfold observe at eq
    dsimp only at eq
    rw [kind] at eq
    cases eq; rfl
  | returned | thrown =>
    unfold observe at eq
    dsimp only at eq
    rw [kind] at eq
    cases eq; rfl

theorem Accepted.preserves {s driver output t} (done : Accepted s driver output t) :
    t.status = s.status := by
  cases done <;> rfl

theorem Accepted.exact_error {s ctor output t} (a : Accepted s (.check ctor) output t) :
    ∃ e, output = .thrown e ∧ s.memory.caught e ctor = true ∧ s = t := by
  cases a with
  | caught hit => exact ⟨_,rfl,hit,rfl⟩

theorem Step.after_throw {s x q es t} (step : Step s (.ask (.check x) q) (es,t)) :
    t.status = .completed := by
  cases step with
  | request called accepted =>
    obtain ⟨_,eq,_,_⟩ := accepted.exact_error
    rw [accepted.preserves]
    exact called.uncaught eq

theorem Step.permanent {s c es t} (step : Step s c (es,t)) (done : s.status = .completed) :
    t.status = .completed := by
  cases step with
  | request called accepted =>
    rw [accepted.preserves]
    exact called.permanent done
  | _ => exact done

theorem Ran.permanent {s cs es t} (ran : Ran s cs (es,t)) (done : s.status = .completed) :
    t.status = .completed := by
  induction cs generalizing s es with
  | nil => cases ran; exact done
  | cons _ _ ih =>
    cases ran with
    | more step tail => exact ih tail (step.permanent done)
end JsProof.Test262.GeneratorControl
