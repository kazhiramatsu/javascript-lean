import FlowClassSeries
import Test262CopyHelper

/-! The writable, enumerable and configurable data helper for an
    arbitrary realm. Keep the trial write, restoration and deletion
    separate so later instructions observe the destructive probe. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.DataProbe
open Objects (Heap Object Key ObjectId)
open Linear (Code effect fetch)
open Linear.Commands (receipt)
open Test262.CopyScripts (verify Probed)

variable {S : Type}

def replace (id : ObjectId) (o : Object) : Code (Heap S) Unit :=
  .read fun h => .write (h.setNode id o) (.done ())

def check (id : ObjectId) (name : Values.Text) (old sample : Objects.Value) :
    Code (Heap S) Unit :=
  .read fun h => fetch (h.node id) fun o =>
    let k := Key.string name
    if o.own k = some (.fresh old) then
      let changed := o.put k (.fresh sample)
      let restored := changed.put k (.fresh old)
      (replace id changed).bind fun _ =>
      (replace id restored).bind fun _ =>
      replace id (restored.erase k)
    else .blocked "expected ordinary writable data property"

theorem check_effect (id name old sample) (h : Heap S) :
    effect (check id name old sample) h = (verify h id name old sample).map receipt := by
  rw [check,effect,verify]
  cases h.node id with
  | none => rfl
  | some o =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    by_cases yes : o.own (.string name) = some (.fresh old)
    · rw [ite_eq_left yes,ite_eq_left yes]; rfl
    · rw [ite_eq_right yes,ite_eq_right yes]; rfl

theorem checked {h t : Heap S} {id name old sample} :
    Runs Linear.machine (check id name old sample) h () t ↔
      verify h id name old sample = some t :=
  Linear.Commands.exact_run (check_effect ..)

end JsProof.Flow.DataProbe
