import JModelImmutableWindowHooks

/-!
Execute a slice using the live source and callback world as a state
component. The destination cell is held across callbacks. Only an
accepted result can install a fresh destination and copy its bytes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableWindowCall
open Test262 Objects Objects.Buffers Objects.Buffers.Lock
open Objects.Buffers.Lock.Window
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Test262.BufferWindow
open Flow.Linear (store)
open ImmutableMachine (put update)
open ImmutableWindowHooks (argument realizes put_eq)
open ImmutableWindowGate (call)
variable {m t : BufferWindow.Machine} {a z : BufferWindow.Input} {want : Want}

def frame : Flow.Linear.Cell BufferWindow.Machine (Buffer × World) where
  get m := (m.source,m.state)
  put m r := ⟨r.1,r.2,m.destination⟩
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def invoke (a z : BufferWindow.Input) (want : Want) : Code BufferWindow.Machine Unit :=
  .read fun m =>
    (frame.embed (call (argument a) (argument z))).bind fun result =>
      put fun current => BufferWindow.resume want m (result,current.source,current.state)

theorem invoke_eq :
    store (invoke a z want) m = BufferWindow.invoke m a z want := by
  rw [invoke,Flow.Linear.store_read,Flow.Linear.store_bind,Flow.Linear.Cell.embedded,
    ImmutableWindowGate.effect_eq (realizes a) (realizes z),BufferWindow.invoke]
  change (Option.map _ (slice m.source a.run z.run m.state) >>= _) = _
  cases slice m.source a.run z.run m.state with
  | none => rfl
  | some x =>
    obtain ⟨r,b,s⟩ := x
    exact put_eq _ _

theorem invoked : Ends (invoke a z want) m () t ↔ Invoked m a z want t := by
  rw [AsyncMachine.relation,Flow.Linear.store_iff,invoke_eq,BufferWindow.invoke_iff]

theorem success (done : Ends (invoke a z .result) m () t) :
    ∃ v s, Ends (call (argument a) (argument z)) (m.source,m.state) (.ok v) (t.source,s) ∧
      t.destination = some v.count ∧ t.state.log = s.log ∧
      Slice.Copied 0 2 v.first v.count s.data t.state.data ∧
      Lock.enter .getter (some (Window.target v)) = .observed true := by
  obtain ⟨v,s,sliced,post⟩ := (invoked.mp done).copied
  exact ⟨v,s,(ImmutableWindowGate.trace (realizes a) (realizes z)).mpr sliced,post⟩

end JsProof.JSCert.Registered.ImmutableWindowCall
