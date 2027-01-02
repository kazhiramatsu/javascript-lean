import JModelModuleSourceQueue
import Test262ModuleSourceIndirect

/-!
A throwsAsync forwarding job settles both its target and the ignored
promise. Adoption, assertion, resumption and reporting are separate
reactions. Each releases the head before mutating the engine.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SourceTransfer
open Test262 Test262.ModuleSourceThrows
open ModuleSourceAwait (completed)
open Flow.Linear (Code store store_read store_write store_then store_iff machine)
open SourceQueue (update update_eq)
open Flow (Runs)
abbrev Job := Async.Job Action
variable {s u : Journal} {t : Timing}

def settle (id : Nat) (r : Async.Outcome) : Code Journal Unit :=
  update fun s => do return {s with engine := ← s.engine.settle id r}

def forward (target ignored : Nat) (r : Async.Outcome) : Code Journal Unit :=
  (settle target r).bind fun _ => settle ignored completed

theorem forward_eq (target ignored : Nat) (r : Async.Outcome) (s : Journal) :
    store (forward target ignored r) s =
      (do return {s with engine := ← forwardResult s.engine r target ignored}) := by
  rw [forward,store_then,settle,update_eq,forwardResult]
  cases s.engine.settle target r with
  | none => rfl
  | some e =>
    change store (settle ignored completed) {s with engine := e} =
      (do return {s with engine := ← e.settle ignored completed})
    rw [settle,update_eq]

def reaction (t : Timing) (j : Job) : Code Journal Unit :=
  match j.1 with
  | .forward target ignored | .transfer target ignored => forward target ignored j.2
  | _ => update fun s => react t s j

theorem reaction_eq (t : Timing) (j : Job) (s : Journal) :
    store (reaction t j) s = react t s j := by
  obtain ⟨a,r⟩ := j
  cases a with
  | forward x y | transfer x y => exact forward_eq x y r s
  | _ => exact update_eq _ _

def next (t : Timing) : Code Journal Unit :=
  .read fun s => match s.engine.queue with
    | [] => .blocked "no remaining helper jobs"
    | job :: tail => .write (pop s tail) (reaction t job)

theorem next_iff : Runs machine (next t) s () u ↔
    ∃ j js, s.engine.queue = j :: js ∧ react t (pop s js) j = some u := by
  rw [store_iff,next,store_read]
  cases s.engine.queue with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_,_,h,_⟩; cases h
  | cons job tail =>
    change store (.write (pop s tail) (reaction t job)) s = some u ↔ _
    rw [store_write,reaction_eq]
    exact ⟨fun h => ⟨_,_,rfl,h⟩,fun ⟨_,_,eq,h⟩ => by cases eq; exact h⟩

def opening (t : Timing) : Code Journal Unit :=
  (update fun _ => startOne {engine := ({} : Engine).alloc} 0 .source t.first).bind fun _ =>
    update fun s => do return {s with engine := ← s.engine.alloc.subscribe 0 (.done s.engine.fresh)}

theorem opening_iff : Runs machine (opening t) s () u ↔ start t = some u := by
  rw [store_iff,opening,store_then,update_eq,start]
  obtain ⟨a,b⟩ := t
  cases a <;> rfl

end JsProof.JSCert.Registered.SourceTransfer
