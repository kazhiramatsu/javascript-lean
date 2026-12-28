import Test262PromiseSpecSource
import Test262PromiseSpecTracker
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSpec.Tests
open AsyncEdge (Driver)

def failed := Async.Outcome.rejected Async.undef
def feed : Driver Nat (List Nat) where
  start := some ([],[.alloc,.settle 0 failed,.on 0 11,.on 0 12,.settle 0 Async.unitResult])
  next _ events job := some (events ++ [job.1],[])
  accept events := decide (events = [11,12])

def lose : Driver Nat (List Nat) :=
  {feed with start := some ([11,12],[.alloc,.settle 0 failed])}

/-- One execution settles twice, with two late but timely subscribers. -/
theorem two : feed.check 2 = true := by kernel_rfl
theorem too_short : feed.check 1 = false := by kernel_rfl

theorem delivery : ∃ jobs, Conforms (callbacks feed) jobs ∧ jobs.length ≤ 2 :=
  (check_iff (opaque_client feed)).mp two

theorem leftover : lose.check 0 = false := by kernel_rfl

theorem orphan : ¬ ∃ jobs, Conforms (callbacks lose) jobs := by
  rw [← passes_iff (opaque_client lose)]
  have run : lose.run 0 = some ⟨[11,12],{
    fresh := 1
    table := [(0,.settled failed),(0,.pending [])]
    unhandled := [0]}⟩ := by kernel_rfl
  exact AsyncEdge.Driver.refute run (fun h => List.cons_ne_nil _ _ h.2)

theorem remove_middle : Delete [0,1,2,3] 1 [0,3,2] := Delete.move [0] [2] 1 3

theorem same_identifiers (i : Nat) : i ∈ [0,3,2] ↔ i ∈ ([0,1,2,3] : List Nat).erase 1 :=
  remove_middle.erase (by decide) i

theorem order_visible : ([0,3,2] : List Nat) ≠ [0,1,2,3].erase 1 := by decide

theorem remove_last : Delete [0,3,2] 2 [0,3] := Delete.last [0,3] 2
theorem never_tracked : Delete [0,3,2] 7 [0,3,2] := by
  apply Delete.absent
  intro h
  simp only [List.mem_cons] at h
  rcases h with eq | eq | eq | eq <;> cases eq

end JsProof.Test262.PromiseSpec.Tests

#print axioms JsProof.Test262.PromiseSpec.Machine
#print axioms JsProof.Test262.PromiseSpec.Command
#print axioms JsProof.Test262.PromiseSpec.Machine.write
#print axioms JsProof.Test262.PromiseSpec.Action
#print axioms JsProof.Test262.PromiseSpec.Segment
#print axioms JsProof.Test262.PromiseSpec.Client
#print axioms JsProof.Test262.PromiseSpec.Drain
#print axioms JsProof.Test262.PromiseSpec.Evaluate
#print axioms JsProof.Test262.PromiseSpec.Conforms
#print axioms JsProof.Test262.PromiseSpec.Valid
#print axioms JsProof.Test262.PromiseSpec.initial
#print axioms JsProof.Test262.PromiseSpec.Valid.allocated
#print axioms JsProof.Test262.PromiseSpec.Valid.absent_pending
#print axioms JsProof.Test262.PromiseSpec.Valid.update
#print axioms JsProof.Test262.PromiseSpec.Action.valid
#print axioms JsProof.Test262.PromiseSpec.Segment.valid
#print axioms JsProof.Test262.PromiseSpec.Drain.final
#print axioms JsProof.Test262.PromiseSpec.Evaluate.final
#print axioms JsProof.Test262.PromiseSpec.Represents
#print axioms JsProof.Test262.PromiseSpec.empty
#print axioms JsProof.Test262.PromiseSpec.Represents.pop
#print axioms JsProof.Test262.PromiseSpec.Represents.clean
#print axioms JsProof.Test262.PromiseSpec.Represents.write
#print axioms JsProof.Test262.PromiseSpec.Represents.create
#print axioms JsProof.Test262.PromiseSpec.Represents.watch
#print axioms JsProof.Test262.PromiseSpec.erase_one
#print axioms JsProof.Test262.PromiseSpec.Represents.ready
#print axioms JsProof.Test262.PromiseSpec.Represents.first
#print axioms JsProof.Test262.PromiseSpec.Action.execute
#print axioms JsProof.Test262.PromiseSpec.enabled
#print axioms JsProof.Test262.PromiseSpec.apply_sound
#print axioms JsProof.Test262.PromiseSpec.Segment.execute
#print axioms JsProof.Test262.PromiseSpec.issue_sound
#print axioms JsProof.Test262.PromiseSpec.Implements
#print axioms JsProof.Test262.PromiseSpec.callbacks
#print axioms JsProof.Test262.PromiseSpec.opaque_client
#print axioms JsProof.Test262.PromiseSpec.send_sound
#print axioms JsProof.Test262.PromiseSpec.sent
#print axioms JsProof.Test262.PromiseSpec.drain_sound
#print axioms JsProof.Test262.PromiseSpec.Drain.execute
#print axioms JsProof.Test262.PromiseSpec.start_sound
#print axioms JsProof.Test262.PromiseSpec.Evaluate.execute
#print axioms JsProof.Test262.PromiseSpec.sound
#print axioms JsProof.Test262.PromiseSpec.Evaluate.complete
#print axioms JsProof.Test262.PromiseSpec.result_iff
#print axioms JsProof.Test262.PromiseSpec.check_iff
#print axioms JsProof.Test262.PromiseSpec.Conforms.execution
#print axioms JsProof.Test262.PromiseSpec.passes_iff
#print axioms JsProof.Test262.PromiseSpec.deterministic
#print axioms JsProof.Test262.PromiseSpec.Source
#print axioms JsProof.Test262.PromiseSpec.source_iff
#print axioms JsProof.Test262.PromiseSpec.Source.delivered
#print axioms JsProof.Test262.PromiseSpec.Delete
#print axioms JsProof.Test262.PromiseSpec.Delete.contents
#print axioms JsProof.Test262.PromiseSpec.reordering
#print axioms JsProof.Test262.PromiseSpec.Delete.unique
#print axioms JsProof.Test262.PromiseSpec.Delete.remaining
#print axioms JsProof.Test262.PromiseSpec.Delete.erase
#print axioms JsProof.Test262.PromiseSpec.Represents.reorder
#print axioms JsProof.Test262.PromiseSpec.Represents.delete
#print axioms JsProof.Test262.PromiseSpec.Represents.append_report
#print axioms JsProof.Test262.PromiseSpec.Tests.failed
#print axioms JsProof.Test262.PromiseSpec.Tests.feed
#print axioms JsProof.Test262.PromiseSpec.Tests.lose
#print axioms JsProof.Test262.PromiseSpec.Tests.two
#print axioms JsProof.Test262.PromiseSpec.Tests.too_short
#print axioms JsProof.Test262.PromiseSpec.Tests.delivery
#print axioms JsProof.Test262.PromiseSpec.Tests.leftover
#print axioms JsProof.Test262.PromiseSpec.Tests.orphan
#print axioms JsProof.Test262.PromiseSpec.Tests.remove_middle
#print axioms JsProof.Test262.PromiseSpec.Tests.same_identifiers
#print axioms JsProof.Test262.PromiseSpec.Tests.order_visible
#print axioms JsProof.Test262.PromiseSpec.Tests.remove_last
#print axioms JsProof.Test262.PromiseSpec.Tests.never_tracked
