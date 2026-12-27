import Test262IntrinsicVerifyApproval

/-!
A layout supplies ordinary properties on the represented paths in one heap.
Call and construction capabilities are independent predicates constrained by
ECMA-262 (2025) §6.1.7.2. Both guards are checked before any dispatch.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicVerify
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntrinsicOwn (Reads HasSlot)
variable {S : Type}

structure Capabilities where
  callable : ObjectId → Bool
  constructor : ObjectId → Bool
  lawful : ∀ i, constructor i = true → callable i = true

structure Layout (S : Type) where
  heap : Heap S
  global : ObjectId
  caps : Capabilities
  base : ObjectId
  property : Key
  value : V
  holder : ObjectId
  attr : Key

inductive Tagged (caps : Capabilities) : Tag → V → Prop where
  | function : caps.callable i = true → Tagged caps .function (.object i)
  | object : caps.callable i = false → Tagged caps .object (.object i)
  | symbol : Tagged caps .symbol (.symbol i)

def Target.Bound (r : Layout S) : Target → Prop
  | .path (.global name) => r.global = r.base ∧ r.property = key name
  | .path (.field name k) =>
    Reads r.heap r.global (key name) (.object r.base) ∧ r.property = key k
  | .path (.member name k) =>
    IntrinsicType.Resolves r.heap r.global (.field name "prototype") (.object r.base) ∧
    r.property = key k
  | .symbolic name k =>
    IntrinsicType.Resolves r.heap r.global (.field name "prototype") (.object r.base) ∧
    ∃ id, IntrinsicType.Resolves r.heap r.global (.field "Symbol" k) (.symbol id) ∧
      r.property = .symbol id

def Slot.Located (r : Layout S) : Slot → Prop
  | .direct => r.holder = r.base ∧ r.attr = r.property
  | .name _ => r.value = .object r.holder ∧ r.attr = key "name"
  | .length _ => r.value = .object r.holder ∧ r.attr = key "length"

structure Prepared (r : Layout S) (p : Program) (s : Site) : Prop where
  resolve : p.target.Bound r
  primary : HasSlot r.heap r.base r.property (.data r.value s.mutable false s.mutable)
  value : Tagged r.caps s.tag r.value
  choose : s.slot.Located r
  entry : HasSlot r.heap r.holder r.attr (s.descriptor r.value)

def Layout.Read (r : Layout S) (target : Target) : Prop :=
  target.Bound r ∧ Reads r.heap r.base r.property r.value

variable {r : Layout S} {p : Program} {s : Site}
  {caps : Capabilities} {tag : Tag} {v : V}

theorem Prepared.read (ready : Prepared r p s) : r.Read p.target :=
  ⟨ready.resolve,ready.primary.read⟩

theorem Tagged.type (shape : Tagged caps tag v) :
    IntrinsicType.typeOf caps.callable v = tag.answer := by
  cases shape with
  | function call => rw [IntrinsicType.typeOf,call]; rfl
  | object call => rw [IntrinsicType.typeOf,call]; rfl
  | symbol => rfl

theorem Tagged.distinct (shape : Tagged caps tag v) : v ≠ str "unlikelyValue" := by
  cases shape <;> intro eq <;> cases eq

inductive Mode where
  | invoke | construct

def allowed (caps : Capabilities) (op : Mode) (i : ObjectId) : Bool :=
  match op with
  | .invoke => caps.callable i
  | .construct => caps.constructor i

def enter (op : Mode) (caps : Capabilities) (h : Heap S) (i : ObjectId)
    (dispatch : Heap S → Outcome S V) : Outcome S V :=
  if allowed caps op i then dispatch h else (.typeError,h)

def Rejected (r : Layout S) (op : Mode) : Prop :=
  ∃ i, r.value = .object i ∧ ∀ dispatch,
    enter op r.caps r.heap i dispatch = (.typeError,r.heap)

theorem not_constructible {i : ObjectId} (refused : caps.callable i = false) :
    caps.constructor i = false := by
  cases h : caps.constructor i with
  | false => rfl
  | true => have yes := caps.lawful i h; rw [refused] at yes; cases yes

theorem reject_attempts (shape : Tagged r.caps .object r.value) :
    Rejected r .invoke ∧ Rejected r .construct := by
  generalize eq : r.value = value at shape
  cases shape with
  | @object i call =>
    constructor
    · exact ⟨i,eq,fun _ => by rw [enter,allowed,call];rfl⟩
    · exact ⟨i,eq,fun _ => by rw [enter,allowed,not_constructible call];rfl⟩
end JsProof.Test262.IntrinsicVerify
