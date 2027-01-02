import FlowClassScriptFunctionCell

/-! Construct the canonical poststate from a fresh target. Set touches only
    the chosen object and cannot alter an unrelated intrinsic. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ScriptCell
open Objects
open Objects.TopLevel (varProperty own_operations)
open Linear (Code effect sequence machine fetch insist)
variable {S : Type} {i j fn : ObjectId} {h t : Heap S} {k : Key}
variable {fire : OrdinaryAccess.Dispatcher S Empty Empty} {call : Calls S}

variable {o : Object}

def afterDefine (h : Heap S) (i : ObjectId) (o : Object) (k : Key) (fn : ObjectId) : Heap S :=
  h.setNode i (o.put k (varProperty (.object fn)))

def afterSet (h : Heap S) (i : ObjectId) (o : Object) (k : Key) (fn : ObjectId) : Heap S :=
  let v := varProperty (.object fn)
  (afterDefine h i o k fn).setNode i ((o.put k v).put k v)

theorem fresh {fn : ObjectId} (node : h.node i = some o) (slot : o.own k = none)
    (ext : o.extensible = true) :
    GlobalVar.bindFunction i h k fn = some (afterSet h i o k fn) := by
  have valid : Properties.define o k (.full (varProperty (.object fn))) =
      some (o.put k (varProperty (.object fn))) := by
    rw [Properties.define,slot,ext]
    change some (Properties.install o k (varProperty (.object fn))) = _
    rw [Properties.install,slot,ite_eq_right (fun no => nomatch no)]
  rw [GlobalVar.bindFunction,node]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_left ⟨slot,ext⟩,valid]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [GlobalVar.write,Heap.node_setNode node]
  simp only [Option.bind_eq_bind,Option.bind_some,guard,Object.own_put,ite_true]
  rfl

theorem function_frame (ok : GlobalVar.bindFunction i h k fn = some t) (ne : j ≠ i) :
    t.node j = h.node j := by
  obtain ⟨o,_,node,free,ext,_⟩ := GlobalVar.functionBound (fun _ _ _ h => (.typeError,h)) ok
  cases Option.some.inj ((fresh (fn := fn) node free ext).symm.trans ok)
  rw [afterSet,Heap.node_setNode_other _ ne,afterDefine,Heap.node_setNode_other _ ne]

end JsProof.Flow.ScriptCell
