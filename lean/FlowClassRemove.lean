import FlowObjectEffect
import Test262PropertyHelper

/-! Ordinary deletion with the precise Boolean result. A rejected
    non-configurable descriptor leaves the world unchanged. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.OrdinaryAccess
open Objects (Heap ObjectId Key)
open ObjectEffect (Code)
variable {S Q R : Type} {sys : System (Heap S) Q R}

def remove (i : ObjectId) (k : Key) : Code S Q R Bool :=
  .read fun h =>
  match h.node i with
  | none => .blocked "missing deletion target"
  | some o =>
    match o.own k with
    | none => .done (.normal true)
    | some d =>
      if d.configurable then .write (h.setNode i (o.erase k)) (.done (.normal true))
      else .done (.normal false)

theorem remove_iff (i k) :
    Effect.Implements sys (remove i k) (fun h => Test262.Properties.delete h i k) := by
  intro h out t
  rw [remove,Runs.read_iff]
  dsimp only [Test262.Properties.delete]
  cases h.node i with
  | none => exact Effect.Implements.blocked _
  | some o =>
    dsimp only
    cases o.own k with
    | none => exact Effect.Implements.done _
    | some d =>
      dsimp only
      cases d.configurable with
      | false => exact Effect.Implements.done _
      | true =>
        rw [ite_eq_left rfl,ite_eq_left rfl,Runs.write_iff]
        exact Effect.Implements.done _

end JsProof.Flow.OrdinaryAccess
