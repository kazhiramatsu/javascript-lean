import ObjectDataViewIndex
import Test262DataViewTable
import Test262DataViewScan
import Test262ArrayStep

/-! A closed sequence of fresh, fixed-length buffer allocations,
views and observations. A throwing conversion hook has one specified
user action and cannot change an unrelated property. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewRange
open Objects DataViews TypedArrayBrands

abbrev lexAll := DataViewScan.lexAll

inductive Hook where
  | valueOf | toString
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Arg where
  | literal (scalar : SearchScripts.Scalar)
  | name (id : String)
  deriving Repr, Lean.ToExpr

inductive Init where
  | empty
  | value (arg : Arg)
  | buffer (size : Nat)
  | view (source : TypedArrayBrands.Buffer) (offset : Nat) (size : Option Nat)
  | bytes (source : TypedArrayBrands.Buffer) (offset : Nat) (size : Option Nat)
  | symbol
  | poisoned (method : Hook)
  deriving Repr, Lean.ToExpr

inductive BufferRef where
  | localId (name : String)
  | fromView (name : String)
  deriving Repr, Lean.ToExpr

structure Invoke where
  receiver : String
  op : Operation
  index : Arg
  value : Option Arg
  little : Bool
  deriving Repr, Lean.ToExpr

inductive Probe where
  | call (invoke : Invoke)
  | getter (receiver : String) (key : DataViews.Getter)
  | byte (receiver : String) (index : Nat)
  deriving Repr, Lean.ToExpr

inductive Expect where
  | same (arg : Arg)
  | typeError | rangeError | test262Error
  deriving Repr, Lean.ToExpr

inductive Statement where
  | bind (name : String) (init : Init)
  | assign (name : String) (init : Init)
  | detach (buffer : BufferRef)
  | observe (probe : Probe) (expected : Expect)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def observation : Statement → Bool
  | .observe .. => true
  | _ => false

def hostOperation : Statement → Bool
  | .detach _ => true
  | _ => false

def requiresHost (body : Program) := body.any hostOperation

structure State where
  heap : Store := {}
  detached : List ObjectId := []
  hooks : List (ObjectId × Hook) := []
  exceptions : List ObjectId := []
  invoked : List (ObjectId × Hook) := []
  deriving Repr, Lean.ToExpr

private def includesId (id : ObjectId) : List ObjectId → Bool
  | [] => false
  | x :: tail => if x = id then true else includesId id tail

def State.observe (h : State) : TypedArrays.Observe := fun id =>
  if includesId id h.detached then .detached else h.heap.load id

def State.target (h : State) (name : String) : Option ObjectId := do
  let .object id ← h.heap.lookup name | none
  return id

def State.slot (h : State) (name : String) : Option Slot := do
  DataViewTable.slots h.heap (← h.target name)

def State.buffer (h : State) : BufferRef → Option ObjectId
  | .localId name => h.target name
  | .fromView name => do return (← h.slot name).buffer

def State.detach (h : State) (id : ObjectId) : Option State := do
  let .live _ := h.observe id | none
  return {h with detached := id :: h.detached}

theorem detached_once {h t : State} {id : ObjectId} (ok : h.detach id = some t) :
    (∃ size, h.observe id = .live size) ∧ t.heap = h.heap ∧ t.observe id = .detached ∧
    t.detach id = none := by
  rw [State.detach] at ok
  cases present : h.observe id with
  | detached => rw [present] at ok;cases ok
  | live n =>
    rw [present] at ok
    cases ok
    have changed : ({h with detached := id :: h.detached} : State).observe id = .detached := by
      rw [State.observe]
      dsimp only
      rw [includesId,ite_eq_left rfl];rfl
    exact ⟨⟨n,rfl⟩,rfl,changed,by rw [State.detach,changed]⟩

theorem other_buffer {h t : State} {id other : ObjectId} (ok : h.detach id = some t)
    (different : other ≠ id) : t.observe other = h.observe other := by
  rw [State.detach] at ok
  cases present : h.observe id with
  | detached => rw [present] at ok;cases ok
  | live n =>
    rw [present] at ok
    cases ok
    rw [State.observe,State.observe]
    dsimp only
    rw [includesId,ite_eq_right (Ne.symm different)]

def Arg.eval (h : State) : Arg → Option V
  | .literal scalar => do return .primitive (← scalar.eval)
  | .name localId => h.heap.lookup localId

private def State.alloc (h : State) (object : Allocation) : V × State :=
  (.object h.heap.next,{h with heap := h.heap.push object})

private def State.makeView (h : State) (source : TypedArrayBrands.Buffer)
    (offset : Nat) (length : Option Nat) (typed : Bool) : Option (V × State) := do
  let (.object id,t) ← source.eval h.heap | none
  let state := {h with heap := t}
  let .live size := state.observe id | none
  guard (offset ≤ size)
  let count := length.getD (size-offset)
  guard (offset + count ≤ size)
  if typed then return state.alloc (.typed ⟨.uint8,id,offset,some count⟩)
  return state.alloc (.dataView id offset count)

def Init.eval (h : State) : Init → Option (V × State)
  | .empty => some (.undef,h)
  | .value arg => do return (← arg.eval h,h)
  | .buffer size => some (h.alloc (.buffer (.live size)))
  | .view source offset size => h.makeView source offset size false
  | .bytes source offset size => h.makeView source offset size true
  | .symbol => some (h.heap.symbol.1,{h with heap := h.heap.symbol.2})
  | .poisoned method =>
    let fn := h.heap.push .plain
    some (.object h.heap.next,
      {h with heap := fn.push .function, hooks := (h.heap.next,method) :: h.hooks})

def State.bind (h : State) (name : String) (init : Init) (declare : Bool) : Option State := do
  guard ((h.heap.lookup name).isNone = declare)
  let (value,t) ← init.eval h
  return {t with heap := t.heap.declare name value}

end JsProof.Test262.DataViewRange
