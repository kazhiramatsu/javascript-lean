import JModelAsyncWaitInput
import Test262AtomicPause

/-!
An optional platform hint acts exclusively on the hardware component.
Repeated calls compose independently of the chosen implementation.
There is no elapsed-time or scheduling postcondition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicPauseSignal
open Test262 Test262.AtomicPause
open Flow.Linear (Code machine insist)
variable {S H : Type} {signal : Option (H → H)} {w t : World S H}
    {v : Values.Datum} {n : Nat}

def pause (signal : Option (H → H)) : Code (World S H) Values.Datum :=
  match signal with
  | none => .done .undef
  | some f => .read fun s => .write {s with hardware := f s.hardware} (.done .undef)

theorem pause_iff :
    Flow.Runs machine (pause signal) w v t ↔ Paused signal w v t := by
  rw [← invoke_iff,Flow.Linear.runs_iff]
  cases signal <;> exact Option.some.injEq _ _ |>.to_iff

def compare (signal : Option (H → H)) : Code (World S H) Unit :=
  (pause signal).bind fun value =>
    insist (Harness.accepts (some true) value .undef) (.done ())

theorem compare_iff : Flow.Runs machine (compare signal) w () t ↔
    ∃ v, Paused signal w v t ∧ t.state = w.state ∧ Harness.Returns (some true) v .undef := by
  rw [compare,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨result,u,ran,last⟩
    obtain ⟨accepted,done⟩ := AsyncWaitInput.guard_iff.mp last
    obtain ⟨_,rfl⟩ := Flow.Runs.done_iff.mp done
    have performed := pause_iff.mp ran
    exact ⟨result,performed,performed.unchanged.2,(Harness.accepts_iff ..).mp accepted⟩
  · rintro ⟨result,paused,_,accepted⟩
    exact ⟨result,t,pause_iff.mpr paused,
      AsyncWaitInput.guard_iff.mpr ⟨(Harness.accepts_iff ..).mpr accepted,.done⟩⟩

def repeated (signal : Option (H → H)) : Nat → Code (World S H) Unit
  | 0 => .done ()
  | n+1 => (pause signal).bind fun _ => repeated signal n

theorem repeated_eq : Flow.Runs machine (repeated signal n) w () t ↔ Repeated signal n w t := by
  induction n generalizing w with
  | zero =>
    rw [repeated,Flow.Runs.done_iff]
    exact ⟨fun ⟨_,h⟩ => h ▸ .zero,fun ok => by cases ok;exact ⟨rfl,rfl⟩⟩
  | succ n ih =>
    rw [repeated,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨value,u,first,last⟩
      have ran := pause_iff.mp first
      cases ran.unchanged.1
      exact .succ ran (ih.mp last)
    · intro ok
      cases ok with
      | succ head tail => exact ⟨_,_,pause_iff.mpr head,ih.mpr tail⟩

theorem hardware_only : Flow.Runs machine (repeated signal n) w () t ↔
    t = {w with hardware := signalAfter signal n w.hardware} :=
  repeated_eq.trans repeated_iff

end JsProof.JSCert.Registered.AtomicPauseSignal
