import Test262TypedArrayInheritance
import Test262ConstructorCalls

/-! Concrete intrinsic callability, newTarget prototype access and
zero-length typed-array construction. The slots projection reserves
the concrete intrinsic addresses without allocating views for them. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.TypedArrayInstances
open Objects TypedArrays TypedArrayBrands TypedArrayFamily

def initial : Store := {objects := List.replicate 24 .plain}

theorem initial_next : initial.next = firstFresh := rfl

theorem unbranded (kind : Element) :
    read initial.slots (.object (address .prototype kind)) = none := by
  cases kind <;> rfl

def typeOf (kind : Element) : Values.Text :=
  Assignments.ascii (if (Node.concrete kind).callable then "function" else "object")

theorem callable (kind : Element) :
    (Node.concrete kind).constructible = true ∧
    (Node.concrete kind).callable = true ∧ typeOf kind = Assignments.ascii "function" :=
  ⟨rfl,callable_ctor rfl,rfl⟩

-- The same property read is used when the constructor is newTarget
-- for a distinct ordinary target and for its own zero-length creation.
def PrototypeRead (kind : Element) (proto : ObjectId) : Prop :=
  let target := address .constructor kind
  let h := projection kind .constructor (.named "prototype")
  ∀ call : Calls Unit,
    Get call h target (TypedArrayProperties.propertyKey (.named "prototype"))
      (.object target) 1 (.normal (.object proto),h)

theorem prototype_read (kind : Element) : PrototypeRead kind (address .prototype kind) := by
  intro call
  refine ⟨_,.own (holder_node _ _ _) ?_,.data (w := false) (e := false) (c := false)⟩
  rw [own_key];rfl

def created (kind : Element) : Object := {prototype := some (address .prototype kind)}

-- Reflect.construct(function () {}, [], intrinsic) uses the ordinary
-- target with an empty body. The intrinsic is only the newTarget.
structure Reflects (kind : Element) : Prop where
  target : Constructors.Constructible .ordinary
  function : (Node.concrete kind).callable = true
  newTarget : (Node.concrete kind).constructible = true
  reads : PrototypeRead kind (address .prototype kind)
  allocation : ∀ (S : Type) (h : Heap S), firstFresh ≤ h.nodes.length →
    let pair := h.allocate (created kind)
    pair.2.node pair.1 = some (created kind) ∧
    (created kind).prototype = some (address .prototype kind) ∧
    address .prototype kind < pair.1

theorem reflects (kind : Element) : Reflects kind := by
  refine ⟨.ordinary,rfl,rfl,prototype_read _,?_⟩
  intro S h fresh
  exact ⟨Heap.node_allocate _ _,rfl,Nat.lt_of_lt_of_le (in_range _ _).2.1 fresh⟩

structure Created (kind : Element) (count : Nat) (h : Store) : Prop where
  constructible : (Node.concrete kind).constructible = true
  reads : PrototypeRead kind (address .prototype kind)
  prototype : (created kind).prototype = some (address .prototype kind)
  witness :
    let out := h.withArray kind count
    let viewId := (h.withBuffer kind count).next
    validate out.slots out.load (.object viewId) =
      .normal ⟨viewId,h.view kind count,.live (count * kind.bytes)⟩
  distinct : address .prototype kind < h.next ∧
    h.next < (h.withBuffer kind count).next ∧
    (h.withBuffer kind count).next < (h.withArray kind count).next

-- This is the postcondition of AllocateTypedArray following successful
-- buffer allocation. The Script fragment supplies only absent or +0
-- length arguments and assumes resources for those empty allocations.
theorem allocate (kind : Element) (count : Nat) {h : Store} (fresh : firstFresh ≤ h.next) :
    Created kind count h := by
  refine ⟨rfl,prototype_read _,rfl,array_valid _ _ _,?_,?_,?_⟩
  · exact Nat.lt_of_lt_of_le (in_range _ _).2.1 fresh
  · rw [Store.withBuffer,advances];exact Nat.lt_succ_self _
  · rw [Store.withArray,advances];exact Nat.lt_succ_self _

theorem empty (kind : Element) : Created kind 0 initial :=
  allocate kind 0 (Nat.le_of_eq initial_next.symm)

theorem unique_parent {kind other : Element}
    (same : (created kind).prototype = some (address .prototype other)) :
    kind = other := (address_unique (Option.some.inj same)).2

inductive Getter where
  | buffer | length | byteOffset | byteLength | tag
  deriving Repr, DecidableEq, Lean.ToExpr

def Getter.name : Getter → String
  | .buffer => "buffer"
  | .length => "length"
  | .byteOffset => "byteOffset"
  | .byteLength => "byteLength"
  | .tag => "[Symbol.toStringTag]"

def Getter.key : Getter → Member
  | .tag => .tag
  | g => .named g.name

def Getter.result : Getter → Observation
  | .tag => .returned .undef
  | _ => .fail .slot

private theorem Getter.present (g : Getter) :
    (resolve .getter g.name).isSome = true := by cases g <;> rfl

def Getter.entry (g : Getter) : Entry :=
  (resolve .getter g.name).get g.present

theorem Getter.located (g : Getter) :
    resolve .getter g.name = some g.entry := by cases g <;> rfl

theorem Getter.descriptor (g : Getter) :
    field .prototype g.key = none ∧
    shared .prototype g.key = some (.accessor (some g.entry.id) none false true) := by
  cases g <;> exact ⟨rfl,rfl⟩

theorem Getter.apply (g : Getter) {h : Store} {receiver : V}
    (miss : read h.slots receiver = none) :
    TypedArrayBrands.call h (.object g.entry.id) receiver [] = some g.result := by
  rw [TypedArrayBrands.call,(method_flags h g.located).1]
  dsimp only [Bool.not_true,Bool.false_eq_true,ite_false,Bind.bind,Option.bind]
  rw [method_node h g.located]
  obtain ⟨_,_,buffer,offset,size,units,tag⟩ := slot_first (args := []) miss
  cases g with
  | buffer => exact buffer
  | byteOffset => exact offset
  | byteLength => exact size
  | length => exact units
  | tag => exact tag

def dispatch (store : Store) (fallback : Calls S) : Calls S :=
  fun fn this args heap =>
    match TypedArrayBrands.call store (.object fn) this args with
    | some reply => (reply.completion,heap)
    | none => fallback fn this args heap

def Returns (kind : Element) (g : Getter) (result : Objects.Completion V) : Prop :=
  let h := projection kind .prototype g.key
  let proto := address .prototype kind
  ∀ fallback : Calls Unit,
    Get (dispatch initial fallback) h proto (TypedArrayProperties.propertyKey g.key)
      (.object proto) 2 (result,h)

theorem getter (kind : Element) (g : Getter) : Returns kind g g.result.completion := by
  intro fallback
  let h := projection kind .prototype g.key
  let proto := address .prototype kind
  have run : dispatch initial fallback g.entry.id (.object proto) [] h =
      (g.result.completion,h) := by
    rw [dispatch]
    dsimp only [proto]
    rw [g.apply (unbranded kind)]
  exact ⟨_,inherited g.descriptor.1 g.descriptor.2 kind,run ▸ Read.getter⟩

end JsProof.Test262.TypedArrayInstances
