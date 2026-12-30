import Test262RegExpLegacyRealm
import ObjectDelete
import ObjectForInExact
import Test262IntrinsicOwnMaterialize

/-! Two distinct FromPropertyDescriptor allocations. The explicit
descriptor assertions precede the helper's own observation. The helper
consumes the cell by deleting it and does not request restoration. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLegacyBag
open Objects
open Values (Text Number)
open Objects.RegExpLegacyAccess
open RegExpLegacyRealm
open IntrinsicOwn (Part Fresh Reads)

abbrev Store := World Unit

def Own (h : Store) (n : Name) :=
  ∃ obj, h.node 0 = some obj ∧ obj.own n.key = some n.descriptor

def Exposed (h u : Store) (n : Name) (j : ObjectId) :=
  IntrinsicOwn.getOwnDescriptor h 0 2 n.key = some (.normal (.object j),u) ∧
  Fresh h u 2 j n.descriptor

theorem expose {h n} (ok : Own h n) : ∃ j u, Exposed h u n j := by
  obtain ⟨_,node,field⟩ := ok
  exact IntrinsicOwn.returned node field 2

theorem preserves {h u n j m} (step : Exposed h u n j) (ok : Own h m) : Own u m := by
  obtain ⟨obj,node,hit⟩ := ok
  exact ⟨obj,step.2.preserves node,hit⟩

def ReadsGetter (u : Store) (n : Name) (j : ObjectId) :=
  Reads u j Part.getter.key (.object n.getter) ∧ dispatch n.getter = some (.getter n)

theorem getter {h u n j} (step : Exposed h u n j) : ReadsGetter u n j :=
  ⟨step.2.read (f := .getter) rfl,dispatched n⟩

def ReadsSetter (u : Store) (n : Name) (j : ObjectId) :=
  Reads u j Part.setter.key (IntrinsicOwn.functionValue n.setter) ∧
  match n.setter with
  | none => IntrinsicOwn.functionValue n.setter = .undef
  | some i => ∃ b, n = .field .input b ∧ dispatch i = some (.setter b)

theorem setter {h u n j} (step : Exposed h u n j) : ReadsSetter u n j := by
  refine ⟨step.2.read (f := .setter) rfl,?_⟩
  cases n with
  | field f b =>
    cases f with
    | input => exact ⟨b,rfl,assigned b⟩
    | _ => rfl
  | capture d => rfl

structure Hidden (u : Store) (n : Name) : Prop where
  silent : ¬ForIn.Visible u (some 0) n.units
  missed : ∀ {ks t}, ForIn.Walk ForIn.still u (ForIn.start 0) ks t → n.units ∉ ks

theorem hidden {u n} (ok : Own u n) : Hidden u n := by
  obtain ⟨obj,node,hit⟩ := ok
  have silent : ¬ForIn.Visible u (some 0) n.units := by
    intro visible
    have on := (ForIn.own_visible (k := n.units) node hit).mp visible
    cases on
  exact ⟨silent,fun w present => silent (((w.exact 0).2.2 n.units).mp present)⟩

structure Removed (u t : Store) (n : Name) : Prop where
  deleted : Deletion.Removed u 0 n.key (.normal true,t)
  absent : ∃ o, t.node 0 = some o ∧ o.own n.key = none
  unaffected : ∀ m, m ≠ n → Own u m → Own t m

theorem erased {u n} (ok : Own u n) : ∃ t, Removed u t n := by
  obtain ⟨obj,node,hit⟩ := ok
  refine ⟨_,.erase node hit rfl,⟨_,Heap.node_setNode node _,Object.own_erase ..⟩,?_⟩
  rintro m different ⟨o,node',ent⟩
  cases Option.some.inj (node'.symm.trans node)
  have ne : m.key ≠ n.key := fun eq => different (injective (Key.string.inj eq))
  exact ⟨_,Heap.node_setNode node _,(Object.own_erase_other _ ne).trans ent⟩

structure Property (h t : Store) (n : Name) : Prop where
  effects : ∃ j u k v, Exposed h u n j ∧ ReadsGetter u n j ∧ ReadsSetter u n j ∧
    Exposed u v n k ∧ k ≠ j ∧ Reads v k Part.enumerable.key (.primitive (.flag false)) ∧
    Reads v k Part.configurable.key (.primitive (.flag true)) ∧ Hidden v n ∧ Removed v t n
  unaffected : ∀ m, m ≠ n → Own h m → Own t m

theorem property {h n} (ok : Own h n) : ∃ t, Property h t n := by
  obtain ⟨j,u,a⟩ := expose ok
  obtain ⟨k,v,b⟩ := expose (preserves a ok)
  have retained := preserves b (preserves a ok)
  obtain ⟨t,del⟩ := erased retained
  exact ⟨t,⟨j,u,k,v,a,getter a,setter a,b,b.2.distinct a.2.result,
    b.2.read (f := .enumerable) rfl,b.2.read (f := .configurable) rfl,hidden retained,del⟩,
    fun m ne had => del.unaffected m ne (preserves b (preserves a had))⟩

end JsProof.Test262.RegExpLegacyBag
