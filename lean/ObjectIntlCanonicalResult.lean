import ObjectIntlCanonicalDense
import ObjectIsArray

/-!
CreateArrayFromList allocates a fresh ordinary array and defines own
writable, enumerable, configurable indexed entries without invoking
a property named push. Every tested read is resolved on this object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Canonical
open Values (Text)
open Locales (text)
open ArrayCallback.Dense (buffer)
variable {S : Type}

def output (p : ObjectId) (tags : Tags) := buffer (some p) (tags.map text)
def result (p : ObjectId) (h : Heap S) (tags : Tags) := h.allocate (output p tags)
def normal (p : ObjectId) (h : Heap S) (tags : Tags) : Outcome S Value :=
  (.normal (.object h.nodes.length),(result p h tags).2)

def array (S : Type) (id : ObjectId) : Arrays.Brands S :=
  ⟨fun _ i => decide (i = id),fun _ _ => .ordinary⟩

variable {tags : Tags} {h : Heap S} {p k : ObjectId} {v : Value}

structure Created (p : ObjectId) (h : Heap S) (tags : Tags) : Prop where
  fresh : h.node h.nodes.length = none
  returned : produce p tags h = some (normal p h tags)
  node : (normal p h tags).2.node h.nodes.length = some (output p tags)
  classified : Arrays.Classifies (array S h.nodes.length) (normal p h tags).2
    (.object h.nodes.length) (.normal true)
  parent : (output p tags).prototype = some p
  unchanged : (normal p h tags).2.extra = h.extra
  length : ∀ call, Get call (normal p h tags).2 h.nodes.length Assign.lengthKey
    (.object h.nodes.length) 1 (.normal (ArrayCallback.indexValue tags.length),(normal p h tags).2)
  indexed : ∀ k v, k < tags.length → Arrays.slot ((tags.map text).map some) k = some v →
    (output p tags).own (Assign.indexKey k) = some (.fresh v) ∧
    ∀ call, Get call (normal p h tags).2 h.nodes.length (Assign.indexKey k)
      (.object h.nodes.length) 1 (.normal v,(normal p h tags).2)

theorem created (p : ObjectId) (h : Heap S) {tags} (small : tags.length ≤ Arrays.maxLength) :
    Created p h tags := by
  have bound : ((tags.map text).map some).length ≤ Arrays.maxLength := by
    rw [List.length_map,List.length_map]; exact small
  have node : (normal p h tags).2.node h.nodes.length = some (output p tags) :=
    Heap.node_allocate h _
  refine ⟨Heap.allocate_fresh h (output p tags),?_,node,.array node (decide_eq_true rfl),rfl,rfl,?_,?_⟩
  · rw [produce,Arrays.literal,ite_eq_left bound,List.length_map]; rfl
  · have slot : (output p tags).own Assign.lengthKey =
        some (.data (ArrayCallback.indexValue tags.length) true false false) := by
      unfold output buffer
      rw [List.length_map]; rfl
    exact fun _ => ⟨_,.own node slot,.data⟩
  · intro k v inside found
    have slot : (output p tags).own (Assign.indexKey k) = some (.fresh v) := by
      unfold output buffer
      rw [Arrays.build_slot _ _ bound (Nat.lt_of_lt_of_le inside small),found]
      rfl
    exact ⟨slot,fun _ => ⟨_,.own node slot,.data⟩⟩

theorem success {ops : Ops S} {t : Heap S} {input : Value}
    (ok : collectInput ops h input = some (.normal tags,t)) (fits : tags.length ≤ Arrays.maxLength) :
    Created ops.arrayProto t tags ∧ ∀ self,
      run ops h self input = some (normal ops.arrayProto t tags) := by
  have live := created ops.arrayProto t fits
  refine ⟨live,fun self => ?_⟩
  rw [run,ok]
  exact live.returned

end JsProof.Objects.Intl.Canonical
