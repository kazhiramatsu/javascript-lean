import JModelAsyncDriver
import Test262AsyncActivation

/-!
A failed parameter assertion returns its short prefix immediately.
The second write can affect the arguments object only when the live
frame is mapped. The returned observation and the VM heap agree.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Activation
open Test262 Flow.Linear AsyncMachine
open AsyncActivation (Writes num)

def initial (w : Writes) (strict : Bool) := AsyncActivation.enter strict w.defaultValue.isSome (num w.actual)

def writes (w : Writes) : Code AsyncActivation.Frame AsyncActivation.Result :=
  .read fun f =>
  .write (f.writeIndex (num w.index)) <|
  .read fun s =>
    let log := [AsyncActivation.Step.writeIndex w.index,.checkParameter s.a.value w.expectedParameter]
    if s.a.value = num w.expectedParameter then
      .write (s.writeParameter (num w.parameter)) <|
      .read fun t =>
      .done ⟨t,log ++ [.writeParameter w.parameter,.checkIndex t.slot w.expectedIndex],true,
        some (decide (t.slot = some (num w.expectedIndex)))⟩
    else .done ⟨s,log,false,none⟩

def seen (w : Writes) (s : AsyncActivation.Frame) : AsyncActivation.Result :=
  let log := [AsyncActivation.Step.writeIndex w.index,.checkParameter s.a.value w.expectedParameter]
  if s.a.value = num w.expectedParameter then
    let t := s.writeParameter (num w.parameter)
    ⟨t,log ++ [.writeParameter w.parameter,.checkIndex t.slot w.expectedIndex],true,
      some (decide (t.slot = some (num w.expectedIndex)))⟩
  else ⟨s,log,false,none⟩

theorem state (w : Writes) (f : AsyncActivation.Frame) :
    effect (writes w) f =
      some (seen w (f.writeIndex (num w.index)),(seen w (f.writeIndex (num w.index))).finalFrame) := by
  rw [writes,effect,effect,effect]
  generalize f.writeIndex (num w.index) = s
  simp only [seen]
  split <;> rfl

theorem update (w : Writes) (strict : Bool) :
    effect (writes w) (initial w strict) =
      some (w.invoke strict,(w.invoke strict).finalFrame) :=
  state w _

theorem writes_iff {w : Writes} {strict : Bool} {r : AsyncActivation.Result} {f : AsyncActivation.Frame} :
    Ends (writes w) (initial w strict) r f ↔ r = w.invoke strict ∧ f = r.finalFrame := by
  rw [relation,runs_iff,update]
  constructor
  · intro h; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem stopped {w : Writes} {strict : Bool} {r : AsyncActivation.Result} {f : AsyncActivation.Frame}
    (run : Ends (writes w) (initial w strict) r f)
    (bad : w.readParameter strict ≠ num w.expectedParameter) :
    r.log = [.writeIndex w.index,.checkParameter (w.readParameter strict) w.expectedParameter] ∧
    f.Bound (w.mapped strict) (w.readParameter strict) (num w.index) ∧
    r.first = false ∧ r.second = none := by
  obtain ⟨rfl,rfl⟩ := writes_iff.mp run
  have short := w.prefix strict
  dsimp only at short
  rw [ite_eq_right bad] at short
  exact short

end JsProof.JSCert.Registered.Activation
