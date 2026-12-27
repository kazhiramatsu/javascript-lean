import Test262KeyedShapeRead

/-!
Map and Set species are independent getter functions. Populate the
existing size getters with their metadata and keep @@iterator aliases
from KeyedIterator. Descriptor objects are freshly materialized.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Initial)
open GeneratorMeta (Probe)
open ObjectBox (World)

def species (b : Brand) := KeyedIterator.realm.nodes.length + KeyedTable.ordinal b
def symbol := Key.symbol Symbols.Constant.species.id
def iterator := Key.symbol Symbols.Constant.iterator.id

def fn (name : String) := GeneratorMeta.fn ObjectBox.Brand.function.prototype name 0
def getter (i : ObjectId) := Descriptor.accessor (some i) none false true

def extend (h : World) (b : Brand) : World :=
  let c := (KeyedTable.builtin b).put symbol (getter (species b))
  let h := h.setNode (KeyedTable.ctor b) c
  h.setNode (KeyedTable.fn b .size) (fn "get size")

def realm : World :=
  let f := fn "get [Symbol.species]"
  let h := ((KeyedIterator.realm.allocate f).2.allocate f).2
  extend (extend h .map) .set

def initial : KeyedTable.State := {heap := realm}

def Site.fn (s : Site) := match s.slot with
  | .species => species s.brand
  | .size => KeyedTable.fn s.brand .size

def Site.d (s : Site) := getter s.fn

def speciesCall {S : Type} : Calls S := fun method receiver args h =>
  if (method = species .map ∨ method = species .set) ∧ args = [] then (.normal receiver,h)
  else (.typeError,h)

def objectProto := ObjectBox.Brand.ordinary.prototype

structure Pair where
  id : ObjectId
  heap : World

def inspect (h : World) (s : Site) : Option Pair := do
  guard (!s.brand.weak)
  let o ← h.node s.owner
  guard (decide (o.own s.key = some s.d))
  let (.normal (.object id),t) ← IntrinsicOwn.getOwnDescriptor h s.owner objectProto s.key | none
  KeyedTable.verifyRead t id (key "get") (.object s.fn)
  KeyedTable.verifyRead t id (key "set") .undef
  return ⟨id,t⟩

structure DescriptorOf (h : World) (s : Site) (p : Pair) : Prop where
  strong : s.brand.weak = false
  own : ∃ o, h.node s.owner = some o ∧ o.own s.key = some s.d
  ran : IntrinsicOwn.getOwnDescriptor h s.owner objectProto s.key =
    some (.normal (.object p.id),p.heap)
  fresh : IntrinsicOwn.Fresh h p.heap objectProto p.id s.d
  get : ClassBoxed.Data p.heap p.id (key "get") (.object s.fn)
  set : ClassBoxed.Data p.heap p.id (key "set") .undef

variable {s : Site} {p : Pair} {h : World} {b : Brand} {S : Type}

theorem descriptorOf (ok : inspect h s = some p) : DescriptorOf h s p := by
  obtain ⟨_,strong,rest⟩ := unpack ok
  obtain ⟨_,node,rest⟩ := unpack rest
  obtain ⟨_,own,rest⟩ := unpack rest
  have found := of_decide_eq_true (guarded own)
  obtain ⟨j,u,hit,fresh⟩ := IntrinsicOwn.returned node found objectProto
  obtain ⟨⟨_,_⟩,ran,rest⟩ := unpack rest
  cases Option.some.inj (hit.symm.trans ran)
  obtain ⟨⟨⟩,read,rest⟩ := unpack rest
  obtain ⟨⟨⟩,set,done⟩ := unpack rest
  cases done
  exact ⟨Bool.not_eq_true' _ |>.mp (guarded strong),⟨_,node,found⟩,hit,fresh,
    KeyedTable.verify_iff.mp read,KeyedTable.verify_iff.mp set⟩

theorem species_returns (strong : b.weak = false) (receiver : V) (h : Heap S) :
    speciesCall (species b) receiver [] h = (.normal receiver,h) := by
  have valid : (species b = species .map ∨ species b = species .set) ∧ ([] : List V) = [] := by
    cases b with
    | map => exact ⟨.inl rfl,rfl⟩
    | set => exact ⟨.inr rfl,rfl⟩
    | _ => cases strong
  rw [speciesCall,ite_eq_left valid]

theorem site (s : Site) (strong : s.brand.weak = false) :
    ∃ o, realm.node s.owner = some o ∧ o.own s.key = some s.d := by
  cases s with
  | mk b slot => cases b <;> cases slot <;> first | exact ⟨_,rfl,rfl⟩ | cases strong

theorem alias (strong : b.weak = false) :
    ObjectBox.read realm (KeyedTable.proto b) iterator =
      some (.object (KeyedIterator.method b (KeyedIterator.defaultView b))) := by
  cases b <;> first | rfl | cases strong
end JsProof.Test262.KeyedShape
