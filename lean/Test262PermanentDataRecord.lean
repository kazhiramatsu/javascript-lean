import Test262PermanentData
import Test262IntrinsicOwnMaterialize

/-! The snapshot is allocated before the writable probe. Its fields,
all other heap entries and the holder's ordinary property order
survive the attempted deletion of a fixed writable data property. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PermanentData
open Objects
open IntrinsicOwn (contents Reads Fresh getOwnDescriptor)

variable {S : Type} {h t : Heap S} {i : ObjectId} {o : Object}
  {k : Key} {old trial : Objects.Value}

def Observed (call : Calls S) (h : Heap S) (i : ObjectId) (o : Object) (k : Key)
    (old trial : Objects.Value) (proto : ObjectId) :=
  ∃ j u t, getOwnDescriptor h i proto k = some (.normal (.object j),u) ∧
    Fresh h u proto j (descriptor old) ∧ j ≠ i ∧
    (∀ field v, contents (descriptor old) field = some v → Reads u j field.key v) ∧
    Probed call u i o k old trial t ∧
    t.node j = some (IntrinsicOwn.materialize proto (descriptor old)) ∧
    ∀ n object, n ≠ i → h.node n = some object → t.node n = some object

theorem observed (call : Calls S) (node : h.node i = some o)
    (own : o.own k = some (descriptor old)) (distinct : old ≠ trial) (proto : ObjectId) :
    Observed call h i o k old trial proto := by
  obtain ⟨j,u,record,fresh⟩ := IntrinsicOwn.returned node own proto
  obtain ⟨t,probe⟩ := probed call (fresh.preserves node) own distinct
  have diff := fresh.distinct node
  exact ⟨j,u,t,record,fresh,diff,fun _ _ field => fresh.read field,probe,
    (probe.restored.other _ diff).trans fresh.result,
    fun _ _ ne oldNode => (probe.restored.other _ ne).trans (fresh.preserves oldNode)⟩

end JsProof.Test262.PermanentData
