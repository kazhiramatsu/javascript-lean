import ObjectResourceRegister
import ObjectResourceDrain

/-! Receiver checks for the stack methods. Even an ordinary property
with the printed slot name cannot change this result. Validation
of callbacks and all GetMethod operations follow the slot check. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Resources
variable {S : Type} {k : Kind} {h : State S} {x : Value}

structure Invalid (k : Kind) (x : Value) (h : State S) : Prop where
  noSlot : read k x h = none
  field : disposed k x h = .typeError
  stack : openStack k x h = .error .typeError
  take : beginDispose k x h = (.typeError,h)
  transfer : ∀ proto, move k proto x h = (.error .typeError,h)
  add : ∀ l req, register l k x req h = some (.error (.builtin .typeError),h)

theorem invalid_iff : read k x h = none ↔ Invalid k x h := by
  constructor
  · intro missing
    have stop : openStack k x h = .error .typeError := by rw [openStack,missing]
    refine ⟨missing,?_,stop,?_,?_,denied stop⟩
    · rw [disposed,missing]
    · cases x <;> simp only [beginDispose,missing]
    · intro proto
      cases x <;> simp only [move,stop]
  · exact Invalid.noSlot

theorem Invalid.sync (bad : Invalid .sync x h) (p : ObjectId) (invoke : Invoke S) :
    dispose p invoke x h = some (.error .typeError,h) := by
  rw [dispose,bad.take]
  rfl

theorem Invalid.changeNode (bad : Invalid k x h) (i : ObjectId) (o : Object) :
    Invalid k x (h.setNode i o) := invalid_iff.mp bad.noSlot

theorem Invalid.create (bad : Invalid k x h) (o : Object) :
    Invalid k x (h.allocate o).2 := invalid_iff.mp bad.noSlot

theorem otherKind {i : ObjectId} {phase : Phase} {other : Kind}
    (hit : h.extra.stacks i = some (other,phase)) (different : other ≠ k) :
    Invalid k (.object i) h := invalid_iff.mp (incompatible hit different)

theorem forged {i : ObjectId} (absentSlot : h.extra.stacks i = none)
    (k : Kind) (o : Object) (key : Key) (d : Descriptor) :
    Invalid k (.object i) (h.setNode i (o.put key d)) :=
  (invalid_iff.mp (absent absentSlot k)).changeNode ..

end JsProof.Objects.Resources
