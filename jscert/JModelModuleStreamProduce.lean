import JModelModuleStreamIssue
import JModelModuleStreamWatch
import JModelModuleStreamLoop

/-!
The array creates four promises before its first pull. The two generator
clients submit three requests, with a separate consumer clock. Keep the
rejection of request two distinct from an unconsumed fourth request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.StreamProduce
open Test262 Test262.DynamicStreams
open Flow (Runs)
open Flow.Linear (machine)
variable {p : DynamicStreams.Program} {mode : Producer} {wanted : Results}

def ArrayRun (p : DynamicStreams.Program) :=
  (∃ b, Runs machine (StreamIssue.emit p.paths eager) ((),{}) () ((),b) ∧
    b.requests = [packet p.paths.first 0,packet p.paths.second 1,packet p.paths.last 2,
      packet p.paths.first 3]) ∧
  ∀ early, Runs machine (StreamLoop.iterate p.values early eager) [] (stopped p.values)
    [p.values.first,p.values.second] ∧
    StreamLoop.Reported p early ⟨.promise 2,[[.scalar .undef]]⟩

theorem array_iff : ArrayRun p ↔ Eager p := by
  constructor
  · rintro ⟨⟨b,steps,calls⟩,observed⟩
    exact ⟨⟨b,(StreamIssue.issued_iff.mp steps).2,(StreamIssue.size steps).1,calls⟩,
      fun t => (StreamLoop.iterate_iff.mp (observed t).1).1,
      last_fulfilled p.values,fun t => StreamLoop.reported_iff.mp (observed t).2⟩
  · intro h
    obtain ⟨b,sent,_,calls⟩ := h.issued
    exact ⟨⟨b,StreamIssue.issued_iff.mpr ⟨rfl,sent⟩,calls⟩,
      fun t => ⟨StreamLoop.iterate_iff.mpr ⟨h.stops t,rfl⟩,StreamLoop.reported_iff.mpr (h.done t)⟩⟩

def ProducerState (p : DynamicStreams.Program) (mode : Producer) (wanted : Results) :=
  (∃ b, Runs machine (StreamIssue.emit p.paths (DynamicStreams.complete p.values mode).sent)
      ((),{}) () ((),b) ∧ b.requests =
      [packet p.paths.first 0,packet p.paths.second 1,packet p.paths.last 2]) ∧
    ∀ schedule, StreamWatch.Checked p.values mode schedule wanted

theorem drained (h : ProducerState p mode wanted) (t : Timing) :
    Runs machine (StreamBuffer.series p.values mode t) ({},()) ()
      (DynamicStreams.complete p.values mode,()) ∧
    (DynamicStreams.complete p.values mode).buffer.Ordered ∧
    (DynamicStreams.complete p.values mode).buffer.pending = [] := by
  obtain ⟨s,_,start,_,_⟩ := h.2 ⟨t,t⟩
  obtain ⟨same,order,empty,_⟩ := StreamBuffer.drained start
  subst s
  exact ⟨start,order,empty⟩

theorem producer_iff : ProducerState p mode wanted ↔ ProducerRun p mode wanted := by
  constructor
  · intro h
    obtain ⟨b,steps,calls⟩ := h.1
    obtain ⟨_,ordered,empty⟩ := drained h ⟨false,false,false⟩
    exact ⟨rfl,rfl,rfl,rfl,⟨b,(StreamIssue.issued_iff.mp steps).2,
      (StreamIssue.size steps).1,calls⟩,fun t => (StreamBuffer.series_iff.mp (drained h t).1).1,
      ordered,empty,rfl,rfl,fun t => StreamWatch.checked_iff.mp (h.2 t)⟩
  · intro h
    obtain ⟨b,sent,_,calls⟩ := h.requests
    exact ⟨⟨b,StreamIssue.issued_iff.mpr ⟨rfl,sent⟩,calls⟩,
      fun t => StreamWatch.checked_iff.mpr (h.observed t)⟩

theorem expectations (h : ProducerState p mode wanted) : p.values = wanted := by
  let t : Timing := ⟨false,true,false⟩
  exact (inspection _ _ ⟨t,t⟩ _).mp (StreamWatch.checked_iff.mp (h.2 _))

end JsProof.JSCert.Registered.StreamProduce
