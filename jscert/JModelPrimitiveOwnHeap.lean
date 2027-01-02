import JModelPrimitiveOwnClaims

/-! A single heap supplies the Symbol binding, the descriptor and
every expected value. A probe is required at that very owner even
for the guarded branch. -/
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

def payload (item : PrimitiveDescriptor.Program) :=
  Objects.Descriptor.data item.site.value item.writable item.enumerable item.configurable

structure Inspected (item : PrimitiveDescriptor.Program) (h : Heap Unit) : Prop where
  holder : h.node item.site.path.id = some item.site.path.node
  symbol : Trace (equal 0 (key "Symbol") (.object 8)) h () h
  tag : Trace (equal 8 (key "toStringTag") (.symbol 0)) h () h
  own : item.site.path.node.own item.site.field.key = some (payload item)
  descriptor : Trace (IntrinsicPlans.descriptor item.site.path.id item.site.field.key)
    h (payload item) h
  current : Trace (equal item.site.path.id item.site.field.key item.site.value) h () h
  assertions : Trace (claims item.site item.values) h () h
  probe : Probing h item.site.path.id item.site.field.key item.site.value trial item.writable

theorem descriptor (slot : h.node item.site.path.id = some item.site.path.node)
    (own : item.site.path.node.own item.site.field.key = some (payload item)) :
    Trace (IntrinsicPlans.descriptor item.site.path.id item.site.field.key) h (payload item) h :=
  trace_iff.mpr (IntrinsicPlans.descriptor_iff.mpr ⟨⟨_,slot,own⟩,rfl⟩)

theorem inspected (proof : PrimitiveDescriptor.Verified item) :
    Inspected item item.site.path.heap :=
  ⟨proof.source.node,value.mpr proof.symbol.1,value.mpr proof.symbol.2,
    proof.own,descriptor proof.source.node proof.own,value.mpr proof.read,
    initial.mp proof.claims,probing.mp proof.probe⟩

theorem actual (ok : Inspected item h) :
    item.site.path.node.own item.site.field.key =
      some (.data item.site.value item.writable false true) := by
  obtain ⟨_,node,own,_⟩ := ok.probe
  cases Option.some.inj (node.symm.trans ok.holder)
  exact own

theorem post_alloc (ok : Inspected item h) (o : Object) :
    Inspected item (h.allocate o).2 := by
  have node := Objects.Heap.allocate_preserves ok.holder o
  exact ⟨node,value.mpr (shared (by intro eq;cases eq) (value.mp ok.symbol) o),
    value.mpr (shared (by intro eq;cases eq) (value.mp ok.tag) o),ok.own,
    descriptor node ok.own,value.mpr (shared (exists_value _) (value.mp ok.current) o),
    preserved ok.assertions o,probing.mp (fun call =>
      Properties.probed call node (actual ok) (different _))⟩

end JsProof.JSCert.Registered.PrimitiveOwn
