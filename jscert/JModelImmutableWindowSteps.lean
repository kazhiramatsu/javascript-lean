import JModelImmutableWindowCall

/-!
All source operations run through one state component. Writes and
resizes commit their new state before the next comparison. Both a
copied slice and a matched throw can be followed by later actions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableWindowSteps
open Test262 Objects Objects.Buffers Objects.Buffers.Lock
open Objects.Buffers.Lock.Window
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Test262.BufferWindow
open Flow.Linear (store)
open ImmutableMachine (put update)
open ImmutableWindowHooks (mark put_eq)
open ImmutableWindowCall (frame)
variable {m t : BufferWindow.Machine} {op : BufferWindow.Op} {ops : List BufferWindow.Op}

def instruction : BufferWindow.Op → Code BufferWindow.Machine Unit
  | .method =>
    put fun m => if ((BufferBrand.prepare .slice).role BufferBrand.callee).callable then some m else none
  | .alter e => frame.embed (mark e)
  | .write v => put (overwrite v)
  | .call a z w => ImmutableWindowCall.invoke a z w
  | .compare ns =>
    put fun m => if m.destination = some ns.length ∧ matchesBytes m.state.data 0 ns = true
      then some m else none
  | .size n =>
    put fun m => if inspect (.byteLength false) (some m.source.slots) = .normal (sizeValue n)
      then some m else none
  | .log events => put fun m => if m.state.log = events then some m else none
  | .custom args trace name =>
    put fun m => if Custom.invoke m.source.slots.size args = some (trace,name)
      then some m else none

theorem primitive : Ends (instruction op) m () t ↔ Stepped m op t := by
  cases op with
  | call => exact ImmutableWindowCall.invoked
  | alter e =>
    rw [instruction,AsyncMachine.frame,mark,Stepped]
    constructor
    · rintro ⟨⟨b,s⟩,done,rfl⟩
      exact ⟨update.mp done,rfl⟩
    · rintro ⟨action,keep⟩
      refine ⟨(t.source,t.state),update.mpr action,?_⟩
      change BufferWindow.Machine.mk _ _ m.destination = t
      rw [keep]
  | _ =>
    rw [instruction,update,← BufferWindow.step_iff]
    rfl

def sequence := Flow.Series.compile instruction

theorem steps : Ends (sequence ops) m () t ↔ BufferWindow.Steps m ops t := by
  induction ops generalizing m with
  | nil =>
    rw [sequence,AsyncMachine.relation,Flow.Series.empty]
    exact ⟨fun h => h ▸ .done,fun h => by cases h; rfl⟩
  | cons x xs ih =>
    rw [sequence,Flow.Series.compile,ImmutableMachine.next]
    constructor
    · rintro ⟨u,one,rest⟩
      exact .more (primitive.mp one) (ih.mp rest)
    · intro proof
      cases proof with
      | more one rest => exact ⟨_,primitive.mpr one,ih.mpr rest⟩

theorem preserved {v : Nat} (done : Ends (instruction (.write v)) m () t) :
    t.source = m.source ∧ t.destination = m.destination ∧ Preserves m.state.data t.state.data :=
  overwritten (primitive.mp done)

end JsProof.JSCert.Registered.ImmutableWindowSteps
