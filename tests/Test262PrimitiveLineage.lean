import Test262PrimitiveLinks
import ObjectLineage

/-! Relate the projected intrinsic table to both prototype APIs. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.PrimitiveSurface
open Objects

theorem Observed.objectGet {q : Query} (done : Observed q) (r : Boxing.Realm Unit) :
    Lineage.objectGet r q.path.heap (.object q.path.id) =
      some (.normal q.rhs.expected,q.path.heap) := by
  rw [Lineage.object_agrees]
  apply Lineage.direct_iff.mpr
  obtain ⟨o,node,value⟩ := done.obtained
  exact ⟨o,node,by rw [value]⟩

theorem Observed.reflectGet {q : Query} (done : Observed q) :
    Lineage.reflectGet q.path.heap (.object q.path.id) =
      some (.normal q.rhs.expected,q.path.heap) := by
  apply Lineage.direct_iff.mpr
  obtain ⟨o,node,value⟩ := done.obtained
  exact ⟨o,node,by rw [value]⟩

end JsProof.Test262.PrimitiveSurface

#print axioms JsProof.Test262.PrimitiveSurface.Observed.objectGet
#print axioms JsProof.Test262.PrimitiveSurface.Observed.reflectGet
