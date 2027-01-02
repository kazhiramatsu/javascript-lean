import JModelPrimitiveOwnRead

/-! Both forms that allocate a temporary collection can replay all
claims and the descriptor probe at the post-allocation heap. The
probe can delete a slot of the prototype without touching the fresh
collection it was reached from. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.PrimitiveOwn
open Objects (Heap ObjectId Object Key Calls)
open Test262 Test262.PrimitiveSurface
open Test262.PrimitiveHome (key)
open Test262.IntrinsicPlans (Trace Code trace_iff bind_iff equal equal_iff ensure ensure_iff)
variable {p : PrimitiveSurface.Path} {h t : Heap Unit} {s : Site} {i : ObjectId} {k : Key}
  {v : Objects.Value}
open Test262.PrimitiveDescriptor (Expected Program)
open PrimitiveParent (expected Located located value shared slot exists_value)
open AccessorEdge (Probing probing)
variable {item : PrimitiveDescriptor.Program}

structure Collection (item : PrimitiveDescriptor.Program) (i : ObjectId) (t : Heap Unit) : Prop where
  created : Spawned item.site i t
  diff : i ≠ item.site.path.id
  current : Inspected item t
  intact : (t.setNode item.site.path.id
    (item.site.path.node.erase item.site.field.key)).node i = some item.site.emptyReceiver

theorem collection (ok : Inspected item item.site.path.heap)
    (made : item.site.path.heap.allocate item.site.emptyReceiver = (i,t)) :
    Collection item i t := by
  have created := spawned.mpr made
  have diff : i ≠ item.site.path.id := by
    intro same
    have miss := created.freshId
    rw [same,ok.holder] at miss
    cases miss
  have after := post_alloc ok item.site.emptyReceiver
  rw [made] at after
  exact ⟨created,diff,after,(Objects.Heap.node_setNode_other t diff _).trans created.installed⟩

def FromSet (item : PrimitiveDescriptor.Program) :=
  item.site = PrimitiveDescriptor.fromSet ∧ ∃ i h, Collection item i h

theorem alias_set (old : Inspected item item.site.path.heap) :
    PrimitiveDescriptor.Alias item.site ↔ FromSet item := by
  constructor
  · rintro ⟨site,i,t,made,_⟩
    exact ⟨site,_,_,collection old made⟩
  · rintro ⟨site,i,t,run⟩
    exact ⟨site,i,t,spawned.mp run.created,run.created.freshId,run.created.installed,rfl,
      run.current.holder⟩

def ThroughParent (item : PrimitiveDescriptor.Program) :=
  (item.site.path.owner = .map ∨ item.site.path.owner = .weakMap) ∧
  ∃ i h, Collection item i h ∧
    Found h i item.site.field.key item.site.path.id (payload item) ∧
    Received h i item.site.field.key item.site.value

theorem through (old : Inspected item item.site.path.heap) :
    Inherited item.site ↔ ThroughParent item := by
  constructor
  · rintro ⟨brand,i,t,made,unused,query⟩
    have run := collection old made
    exact ⟨brand,i,t,run,found.mpr
      (.parent run.created.installed run.created.noShadow rfl
        (.own run.current.holder run.current.own)),received.mpr query⟩
  · rintro ⟨brand,i,t,run,_,read⟩
    exact ⟨brand,i,t,spawned.mp run.created,run.created.freshId,received.mp read⟩

end JsProof.JSCert.Registered.PrimitiveOwn
