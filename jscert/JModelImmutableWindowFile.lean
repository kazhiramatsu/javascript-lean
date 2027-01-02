import JModelImmutableWindowSteps
import FlowBufferMoveBytes

/-!
Start with a fresh block of the requested shape and paint the optional
pattern before running each script action. The endpoint includes the
source, the complete byte store, the callback log and destination size.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableWindowFile
open Test262 Objects Objects.Buffers Objects.Buffers.Lock
open Objects.Buffers.Lock.Window
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Test262.BufferWindow
open Flow.Linear (store)
open ImmutableMachine (put update)
open ImmutableWindowSteps (sequence instruction steps)
variable {m t : BufferWindow.Machine} {p : BufferWindow.Program} {strict : Bool}

def Initial (i : BufferWindow.Init) (m : BufferWindow.Machine) :=
  i.size ≤ 255 ∧
  Ends (ImmutableMachine.ask fun size => Slots.create false size i.cap) i.size m.source.slots i.size ∧
  (m.source.immutable = false ∧ m.state.log = [] ∧ m.destination = none) ∧
  Ends (BufferMoveComposition.fill 0 0 i.pattern) Objects.DataViews.zeros () m.state.data

theorem initial_iff {i : BufferWindow.Init} : Initial i m ↔ Started i m := by
  rw [Initial,ImmutableMachine.query,AsyncMachine.relation,Flow.Linear.store_iff,
    BufferMoveComposition.fill_eq]
  exact ⟨fun ⟨a,⟨b,_⟩,c,d⟩ => ⟨a,b,c,d⟩,fun z => ⟨z.size,⟨z.shared,rfl⟩,z.fresh,z.filled⟩⟩

def Evidence (p : BufferWindow.Program) (t : BufferWindow.Machine) :=
  ∃ m, Initial p.init m ∧ Ends (sequence p.operations) m () t

theorem evidence_iff : Evidence p t ↔ BufferWindow.Runs strict p t :=
  exists_congr fun _ => and_congr initial_iff steps

theorem split {xs ys : List BufferWindow.Op} :
    Ends (sequence (xs ++ ys)) m () t ↔
      ∃ mid, Ends (sequence xs) m () mid ∧ Ends (sequence ys) mid () t := by
  rw [AsyncMachine.relation,sequence,Flow.Series.append]
  exact exists_congr fun _ => and_congr AsyncMachine.relation.symm AsyncMachine.relation.symm

theorem call_at {xs ys : List BufferWindow.Op} {a z w}
    (ran : Evidence p t) (site : p.operations = xs ++ .call a z w :: ys) :
    ∃ start before after, Initial p.init start ∧ Ends (sequence xs) start () before ∧
      Invoked before a z w after ∧ Ends (sequence ys) after () t := by
  obtain ⟨start,fresh,all⟩ := ran
  rw [site,split] at all
  obtain ⟨before,front,last⟩ := all
  rw [sequence,Flow.Series.compile,ImmutableMachine.next] at last
  obtain ⟨after,body,rest⟩ := last
  exact ⟨_,_,_,fresh,front,ImmutableWindowCall.invoked.mp body,rest⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {helper : Bool} {src : String} :
    BufferWindow.Verified helper strict src ↔ Accepted sys s BufferWindow.lex BufferWindow.parse
      strict src (fun p => p.helper = helper ∧ ∃ t, Evidence p t) :=
  ImmutableMachine.source (run := BufferWindow.Runs strict)
    (pick := BufferWindow.Program.helper) evidence_iff

end JsProof.JSCert.Registered.ImmutableWindowFile
