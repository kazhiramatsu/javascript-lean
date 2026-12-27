import ObjectDataViewAllocation
import Test262DataViewByteArguments

/-! A closed realm for direct DataView construction. The compact
Store reserves distinct addresses for DataView, DataView.prototype
and Function.prototype before user allocation. Buffers are fixed
and shared buffers have no competing agent. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewDirect
open Objects DataViews TypedArrayBrands
open DataViewRange (State Hook Arg)
open DataViewBytes (World)

def constructor := cutoff
def prototype := cutoff + 1
def functionProto := cutoff + 2

def initialStore : Store := ((({} : Store).push .function).push .plain).push .concise
def initial : World := {scope := {heap := initialStore}}

theorem reserved :
    initialStore.next = cutoff + 3 ∧
    initialStore.constructible (.object constructor) = true ∧
    initialStore.callable (.object constructor) = true ∧
    initialStore.callable (.object functionProto) = true ∧
    initialStore.constructible (.object functionProto) = false ∧
    DataViewTable.slots initialStore prototype = none := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

inductive Base where
  | atom (a : DataViewBytes.Atom)
  | array | plain
  | buffer (shared : Bool) (n : Nat)
  deriving Repr, Lean.ToExpr

def push (s : State) (a : Allocation) : V × State :=
  (.object s.heap.next,{s with heap := s.heap.push a})

def Base.eval (s : State) : Base → Option (V × State)
  | .atom (.arg a) => do return (← a.eval s,s)
  | .atom .symbol => some (s.heap.symbol.1,{s with heap := s.heap.symbol.2})
  | .array => some (push s .array)
  | .plain => some (push s .plain)
  | .buffer _ n => some (push s (.buffer (.live n)))

def branded (h : Store) : V → Option ObjectId
  | .object id =>
    match h.node id with
    | some (.allocated (.buffer _)) => some id
    | _ => none
  | _ => none

theorem branded_iff {h : Store} {x : V} {id : ObjectId} :
    branded h x = some id ↔ x = .object id ∧ ∃ cap, h.node id = some (.allocated (.buffer cap)) := by
  constructor
  · intro hit
    cases x with
    | object j =>
      rw [branded] at hit
      cases node : h.node j with
      | none => rw [node] at hit;cases hit
      | some n =>
        rw [node] at hit
        cases n with
        | allocated a =>
          cases a <;> first | cases hit;exact ⟨rfl,_,node⟩ | cases hit
        | _ => cases hit
    | _ => cases hit
  · rintro ⟨rfl,cap,node⟩
    rw [branded,node]

theorem allocation (s : State) (shared : Bool) (n : Nat) :
    Base.eval s (.buffer shared n) = some (push s (.buffer (.live n))) ∧
    branded (s.heap.push (.buffer (.live n))) (.object s.heap.next) = some s.heap.next :=
  ⟨rfl,branded_iff.mpr ⟨rfl,_,fresh_node _ _⟩⟩

theorem typed_not_buffer {h : Store} (typed : h.slots i = some t) :
    branded h (.object i) = none := by
  rw [Store.slots] at typed
  rw [branded]
  cases node : h.node i with
  | none => rfl
  | some n =>
    rw [node] at typed
    cases n with
    | allocated a => cases a <;> first | rfl | cases typed
    | _ => rfl

theorem view_not_buffer {h : Store} (view : DataViewTable.slots h i = some v) :
    branded h (.object i) = none := by
  obtain ⟨_,_,node⟩ := DataViewTable.slot_iff.mp view
  rw [branded,node]

def int8 (h : Store) := h.withArray .int8 0

theorem int8_typed (h : Store) :
    (int8 h).slots (h.withBuffer .int8 0).next = some (h.view .int8 0) :=
  typed_slot _ _

-- Own properties relevant to the closed projection.
def ctorKey := Key.string (Assignments.ascii "constructor")
def viewObject := ({prototype := some prototype} : Object)
def prototypeObject := ({} : Object).put ctorKey (.data (.object constructor) true false true)
def functionObject := ({prototype := some functionProto} : Object)

theorem inherits : viewObject.prototype = some prototype ∧ viewObject.own ctorKey = none ∧
    prototypeObject.own ctorKey = some (.data (.object constructor) true false true) :=
  ⟨rfl,rfl,Object.own_put _ _ _⟩

-- The two adjacent nodes are a renaming of the projected view and
-- its prototype. The constructor identity is preserved as a value.
def link : Heap Unit := ⟨[{prototype := some 1},prototypeObject],()⟩

theorem inherited_constructor (call : Calls Unit) :
    Get call link 0 ctorKey (.object 0) 2 (.normal (.object constructor),link) :=
  get_iff.mpr rfl

end JsProof.Test262.DataViewDirect
