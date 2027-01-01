import FlowLinearComponent
import FlowLinearStore

/-!
Keep the surrounding store when a component only returns a new
local store. A blocked operation is still blocked after lifting.
-/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow.Linear

variable {S W : Type} (l : Projection S W)

theorem lift_store (x : Code S Unit) (w : W) :
    store (l.lift id x) w = (store x (l.view w)).map (l.put w) := by
  rw [store,lift_eq,store_effect]
  cases store x (l.view w) <;> rfl

theorem lift_then (x y : Code S Unit) (w : W) :
    store (l.lift id (x.bind fun _ => y)) w =
      store ((l.lift id x).bind fun _ => l.lift id y) w := by
  rw [lift_store,store_then,store_then,lift_store]
  cases store x (l.view w) with
  | none => rfl
  | some s =>
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
    rw [lift_store,l.read_put]
    cases store y s with
    | none => rfl
    | some t => exact congrArg some (l.last w s t).symm

theorem lifted {x : Code S Unit} {op : S → Option S} (h : ∀ s, store x s = op s)
    (w : W) : store (l.lift id x) w = (op (l.view w)).map (l.put w) := by
  rw [lift_store,h]

end JsProof.Flow.Linear
