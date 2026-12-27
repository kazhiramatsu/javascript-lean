import Test262DataViewBrand
import Test262DataViewDirectRealm
import Test262TypedArrayPropertySites
import Test262Properties

/-! ECMA-262 (2025) §§18 and 25.3.4. The three accessors have no
setter. Reading the descriptor does not execute its getter. Invoking
the getter with the prototype or undefined fails its brand check. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewAccess
open Objects DataViews
open TypedArrayBrands (V)

def address : Getter → ObjectId
  | .buffer => DataViewDirect.initialStore.next
  | .byteLength => DataViewDirect.initialStore.next + 1
  | .byteOffset => DataViewDirect.initialStore.next + 2

def key (g : Getter) := Key.string (Assignments.ascii (DataViewTable.accessorKey g))

def descriptor (g : Getter) := Descriptor.accessor (some (address g)) none false true

def prototype : Object :=
  ((({} : Object).put (key .buffer) (descriptor .buffer)).put (key .byteLength)
    (descriptor .byteLength)).put (key .byteOffset) (descriptor .byteOffset)

theorem own (g : Getter) : prototype.own (key g) = some (descriptor g) := by
  cases g <;> rfl

def getterKey := Key.string (Assignments.ascii "get")
def setterKey := Key.string (Assignments.ascii "set")

def returned (g : Getter) : Object :=
  (({} : Object).put getterKey (.fresh (.object (address g)))).put setterKey (.fresh .undef)

theorem extracted (g : Getter) (call : Calls Unit) :
    let h : Heap Unit := ⟨[returned g],()⟩
    Get call h 0 getterKey (.object 0) 1 (.normal (.object (address g)),h) ∧
      Get call h 0 setterKey (.object 0) 1 (.normal .undef,h) :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩

theorem distinct (a b : Getter) (eq : address a = address b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases eq

def invoke (g : Getter) (value : V) :=
  DataViews.get (DataViewTable.slots DataViewDirect.initialStore)
    DataViewDirect.initialStore.load value g

def receiver (bare : Bool) : V :=
  if bare then .undef else .object DataViewDirect.prototype

theorem rejected (g : Getter) (bare : Bool) :
    invoke g (receiver bare) = .error .brand := by
  cases bare <;> exact getter_missing rfl _ g

def call (g : Getter) : Calls Unit := fun fn self args h =>
  if fn = address g ∧ args = [] then
    match invoke g self with
    | .ok v => (.normal v,h)
    | .error .brand | .error .bounds => (.typeError,h)
    | .error _ => (.throwValue .undef,h)
  else (.throwValue .undef,h)

theorem ordinary_call (g : Getter) (bare : Bool) (h : Heap Unit) :
    call g (address g) (receiver bare) [] h = (.typeError,h) := by
  rw [call,ite_eq_left ⟨rfl,rfl⟩,rejected]

-- The projected prototype retains its script identity.
def heap : Heap Unit :=
  (Heap.allocate ⟨List.replicate DataViewDirect.prototype {},()⟩ prototype).2

theorem slot : heap.node DataViewDirect.prototype = some prototype := by
  have found := Heap.node_allocate (⟨List.replicate DataViewDirect.prototype {},()⟩ : Heap Unit)
    prototype
  change heap.node (List.replicate DataViewDirect.prototype ({} : Object)).length = _ at found
  rw [List.length_replicate] at found
  exact found

theorem direct_get (g : Getter) :
    Get (call g) heap DataViewDirect.prototype (key g)
      (.object DataViewDirect.prototype) 1 (.typeError,heap) := by
  refine ⟨_,.own slot (own g),?_⟩
  exact read_iff.mpr (ordinary_call g false heap)

def deleted (g : Getter) := heap.setNode DataViewDirect.prototype (prototype.erase (key g))

theorem attributes (g : Getter) :
    ¬ Properties.Enumerates heap DataViewDirect.prototype (key g) ∧
    Properties.delete heap DataViewDirect.prototype (key g) = some (.normal true,deleted g) ∧
    (deleted g).node DataViewDirect.prototype = some (prototype.erase (key g)) ∧
    (prototype.erase (key g)).own (key g) = none := by
  refine ⟨?_,Properties.delete_present slot (own g) rfl⟩
  intro occurs
  cases occurs with
  | own hit found visible =>
    cases Option.some.inj (slot.symm.trans hit)
    change prototype.own (key g) = some _ at found
    rw [own g] at found
    cases found;cases visible
  | parent hit absent =>
    cases Option.some.inj (slot.symm.trans hit)
    change prototype.own (key g) = none at absent
    rw [own g] at absent
    cases absent

def tag := TypedArrayProperties.propertyKey .tag
def tagValue := TypedArrayBrands.string "DataView"
def tagged := prototype.put tag (.data tagValue false false true)

theorem tag_hidden (h : Heap Unit) (call : Calls Unit) :
    let pair := h.allocate tagged
    Get call pair.2 pair.1 tag (.object pair.1) 1 (.normal tagValue,pair.2) ∧
    ∃ after, Properties.Probed call pair.2 pair.1 tag tagValue
      (TypedArrayBrands.string "unlikelyValue") false after := by
  have found := h.node_allocate tagged
  have data : tagged.own tag = some (.data tagValue false false true) := Object.own_put _ _ _
  exact ⟨⟨_,.own found data,.data⟩,Properties.probed call found data (by decide)⟩

end JsProof.Test262.DataViewAccess
