import ObjectIntegrityOrdinary

/-! ECMA-262 2025 §§7.3.15 and 20.1.2.22. The public result of
Object.seal is the original receiver even when a proxy forwards the
internal methods to another identity. Preserve every other node, all
slot data and every value, writability and enumerability attribute. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Integrity.Fresh
variable {S : Type} {ops : Ops S} {h : Heap S} {i target : ObjectId} {o : Object}

def post (h : Heap S) (target : ObjectId) (o : Object) :=
  h.setNode target (protect .sealed o)

structure Seals (ops : Ops S) (h : Heap S) (i target : ObjectId) (o : Object) : Prop where
  before : h.node target = some o
  steps : Runs ops h i (.set .sealed) (.normal true,post h target o)
  returns : Integrity.apply ops h (.object i) (.set .sealed) =
    some (.normal (.object i),post h target o)

theorem establish (slot : h.node target = some o)
    (yes : run ops h i (.set .sealed) = some (.normal true,post h target o)) :
    Seals ops h i target o := by
  refine ⟨slot,run_iff.mp yes,?_⟩
  rw [Integrity.apply,yes]
  rfl

theorem on_ordinary (slot : h.node i = some o) (unique : o.Unique) :
    Seals ordinary h i i o := establish slot (run_set slot unique .sealed)

theorem on_empty (slot : h.node target = some o) (empty : o.properties = [])
    (closed : ops.prevent h i = some (.normal true,h.setNode target (close o)))
    (keys : ops.keys (h.setNode target (close o)) i =
      some (.normal [],h.setNode target (close o))) :
    Seals ops h i target o := by
  apply establish slot
  rw [closed_first closed keys]
  have identity : protect .sealed o = close o := by rw [protect,close,empty];rfl
  rw [post,identity]
  rfl

theorem frame (s : Seals ops h i target o) :
    (post h target o).node target = some (protect .sealed o) ∧
    (post h target o).extra = h.extra ∧
    ∀ j, j ≠ target → (post h target o).node j = h.node j :=
  ⟨Heap.node_setNode s.before _,rfl,fun _ ne => Heap.node_setNode_other h ne _⟩

theorem resulting (s : Seals ops h i target o) :
    ∃ out, (post h target o).node target = some out ∧ out.extensible = false ∧
      out.prototype = o.prototype ∧ out.ownKeys = o.ownKeys ∧
      ∀ k, out.own k = (o.own k).map (restrict .sealed) :=
  ⟨_,(frame s).1,rfl,rfl,ownKeys .sealed o,own .sealed o⟩

theorem stable (slot : h.node i = some o) (distinct : o.Unique) :
    run ordinary (post h i o) i (.check .sealed) =
      some (.normal true,post h i o) ∧
    Integrity.apply ordinary (post h i o) (.object i) (.set .sealed) =
      some (.normal (.object i),post h i o) := by
  have changed := (frame (on_ordinary slot distinct)).1
  constructor
  · rw [run_check changed,test_after]
  · rw [(on_ordinary changed (unique .sealed distinct)).returns]
    unfold post
    rw [idempotent]
    unfold Heap.setNode
    dsimp only
    rw [List.set_set]

end JsProof.Objects.Integrity.Fresh
