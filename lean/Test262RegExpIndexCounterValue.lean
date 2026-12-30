import Test262RegExpIndexCounterUpdate

/-! Ordinary object and fresh own data properties for anonymous
conversion methods. Install fields in source order. Function identity
selects the body closed over the counter. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpIndexCounter
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpCursor (Context Method)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpClosures (write localVar)
open RegExpReplaceCounter (num)
open RegExpMatchReject (put written)

inductive Hook where
  | valueOf | toString
  deriving Lean.ToExpr, DecidableEq

def Hook.key : Hook → Key
  | .valueOf => Conversion.valueOfKey
  | .toString => Conversion.toStringKey

structure Field where
  name : Hook
  body : Body
  deriving Lean.ToExpr

structure Index where
  receiver : ObjectId
  heap : World
  closures : List (ObjectId × Body)

def empty (h : World) : Index :=
  let (i,t) := h.allocate (proto 0)
  ⟨i,t,[]⟩

def selectNode (i : ObjectId) : List (ObjectId × Body) → Option Body
  | [] => none
  | (j,b) :: rest => if j = i then some b else selectNode i rest

def Index.select (a : Index) (i : ObjectId) := selectNode i a.closures

def function := proto RegExpIterator.functionPrototype

def install (a : Index) (f : Field) : Option Index := do
  let o ← a.heap.node a.receiver
  let (j,h) := a.heap.allocate function
  let n := o.put f.name.key (.fresh (.object j))
  return ⟨a.receiver,h.setNode a.receiver n,(j,f.body) :: a.closures⟩

def Installed (a : Index) (f : Field) (b : Index) : Prop :=
  ∃ o j n, a.heap.node a.receiver = some o ∧ a.heap.node j = none ∧
    j ≠ a.receiver ∧ b.receiver = a.receiver ∧ b.heap.node j = some function ∧
    b.heap.node b.receiver = some n ∧ n = o.put f.name.key (.fresh (.object j)) ∧
    n.own f.name.key = some (.fresh (.object j)) ∧ b.select j = some f.body ∧
    install a f = some b

theorem select_head (i j : ObjectId) (f : Field) (a : Index) (h : World) :
    Index.select ⟨i,h,(j,f.body) :: a.closures⟩ j = some f.body := by
  change selectNode j ((j,f.body)::a.closures) = _
  rw [selectNode,ite_eq_left rfl]

theorem installed (ok : install a f = some b) : Installed a f b := by
  have done := ok
  unfold install at ok
  obtain ⟨o,found,hit⟩ := Assign.bind_some_iff.mp ok
  let j := (a.heap.allocate function).1
  have fresh : a.heap.node j = none := a.heap.allocate_fresh _
  have ne : j ≠ a.receiver := by
    intro e
    rw [e,found] at fresh
    cases fresh
  have eq := Option.some.inj hit
  subst b
  refine ⟨o,j,_,found,fresh,ne,rfl,?_,Heap.node_setNode
    (Heap.allocate_preserves found function) _,rfl,Object.own_put o _ _,?_,done⟩
  · rw [Heap.node_setNode_other _ ne]; exact a.heap.node_allocate _
  · exact select_head _ _ _ a _

def build : List Field → Index → Option Index
  | [],a => some a
  | f :: fs,a => do build fs (← install a f)

inductive Builds : List Field → Index → Index → Prop
  | nil : Builds [] a a
  | cons : Installed a f u → Builds fs u t → Builds (f::fs) a t

theorem builds (ok : build fs a = some b) : Builds fs a b := by
  induction fs generalizing a with
  | nil => cases ok; exact .nil
  | cons f fs ih =>
    rw [build] at ok
    obtain ⟨_,hit,tail⟩ := Assign.bind_some_iff.mp ok
    exact .cons (installed hit) (ih tail)

end JsProof.Test262.RegExpIndexCounter
