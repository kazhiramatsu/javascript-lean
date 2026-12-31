import Test262TemporalPartial
import ObjectTemporalFastDefine

/-!
The array escapes before the getters are installed. Update elements
in place and preserve all other nodes, including the array backing
store, methods, captured receiver and earlier exceptions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPartialAccess
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo)
open TemporalPartial (Home)
open Objects.Temporal.Partial (excluded)
variable {S : Type} {base w t u v : World S} {r : Realm} {f : Family} {e : TypeErrorInfo}
  {i j a : ObjectId} {strict : Bool}

/-- A property definition changes a single node while fresh objects
    can be appended and every old payload remains in place. -/
structure Outside (w : World S) (j : ObjectId) (t : World S) : Prop where
  extra : t.heap.extra = w.heap.extra
  node : ∀ k o, w.heap.node k = some o → k ≠ j → t.heap.node k = some o
  slots : ∀ k o, w.heap.node k = some o → t.internal k = w.internal k

theorem Outside.extend (ext : w.extendsHeap t) (j : ObjectId) : Outside w j t :=
  ⟨ext.1,fun k o hit _ => (ext.2 k o hit).1,fun k o hit => (ext.2 k o hit).2⟩

theorem Outside.before (p : Outside w j t) (fresh : base.heap.node j = none)
    (ext : base.extendsHeap w) : base.extendsHeap t := by
  refine ⟨p.extra.trans ext.1,?_⟩
  intro k o old
  obtain ⟨seen,slot⟩ := ext.2 k o old
  have other : k ≠ j := by intro eq; subst k; rw [fresh] at old; cases old
  exact ⟨p.node _ _ seen other,(p.slots _ _ seen).trans slot⟩

theorem Outside.keep (p : Outside w j t) (other : i ≠ j) (h : Ready r w f i) :
    Ready r t f i := by
  obtain ⟨x,slot,brand,valid,node⟩ := h
  exact ⟨x,(p.slots _ _ node).trans slot,brand,valid,p.node _ _ node other⟩

def replace (w : World S) (i : ObjectId) (o : Object) :=
  {w with heap := w.heap.setNode i o}

theorem replaced (ext : w.extendsHeap t) (i : ObjectId) (o : Object) :
    Outside w i (replace t i o) := by
  refine ⟨ext.1,?_,fun k n node => (ext.2 _ _ node).2⟩
  intro k n node ne
  exact (Heap.node_setNode_other t.heap ne o).trans (ext.2 _ _ node).1

end JsProof.Test262.TemporalPartialAccess
