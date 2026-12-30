import Test262RegExpCartesianProgram

/-! The exec getter and the function it returns are separate fresh
functions. The function body evaluates a fresh array literal using
the two captured variable reads, in order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpCartesian
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpExecFallback (Atom empty fill Filled filled)
open RegExpCursorStore (number)
open Iteration

structure Site where
  receiver : ObjectId
  getter : ObjectId
  method : ObjectId

def fn := proto functionPrototype
def property (j : ObjectId) := Objects.Descriptor.accessor (some j) none true true
def holder (j : ObjectId) := (proto 0).put RegExpExec.execKey (property j)

def make (p : Program) (h : World) : Option (Site × World) := do
  let (i,u) := h.allocate (proto 0)
  let (j,t) := u.allocate fn
  let z ← place (t.setNode i (holder j)) p.receiver (.object i)
  return (⟨i,j,z.nodes.length⟩,z)

def Made (p : Program) (h : World) (x : Site) (z : World) :=
  ∃ u t, h.allocate (proto 0) = (x.receiver,u) ∧ u.allocate fn = (x.getter,t) ∧
    h.node x.receiver = none ∧ u.node x.getter = none ∧
    (holder x.getter).own RegExpExec.execKey = some (property x.getter) ∧
    (t.setNode x.receiver (holder x.getter)).node x.receiver = some (holder x.getter) ∧
    Placed (t.setNode x.receiver (holder x.getter)) p.receiver (.object x.receiver) z ∧
    x.method = z.nodes.length

theorem made (ok : make p h = some (x,z)) : Made p h x z := by
  obtain ⟨t,assigned,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  have o := h.node_allocate (proto 0)
  exact ⟨_,_,rfl,rfl,h.allocate_fresh (proto 0),(h.allocate (proto 0)).2.allocate_fresh fn,
    Object.own_put _ _ _,Heap.node_setNode (Heap.allocate_preserves o fn) _,placed assigned,rfl⟩

def access (x : Site) : Calls State := fun f recv args h =>
  if f = x.getter then
    if recv = .object x.receiver ∧ args = [] ∧ x.method = h.nodes.length then
      (.normal (.object x.method),(h.allocate fn).2)
    else (.typeError,h)
  else StringScripts.getter f recv args h

theorem accessed (ok : access x x.getter recv args h = (.normal v,t)) :
    recv = .object x.receiver ∧ args = [] ∧ h.node x.method = none ∧
    h.allocate fn = (x.method,t) ∧ v = .object x.method := by
  rw [access,ite_eq_left rfl] at ok
  split at ok
  next yes =>
    cases ok
    refine ⟨yes.1,yes.2.1,?_,?_,rfl⟩
    · rw [yes.2.2];exact h.allocate_fresh fn
    · rw [yes.2.2];rfl
  next => cases ok

def execute (p : Program) (h : World) : Option (Outcome State Objects.Value) := do
  let (i,t) := h.allocate empty
  let a ← loadText t p.matched.name
  let u ← Arrays.insertAtEnd t i 0 (text a)
  let b ← loadText u p.captured.name
  let z ← Arrays.insertAtEnd u i 1 (text b)
  return (.normal (.object i),z)

def Executed (p : Program) (h : World) (out : Outcome State Objects.Value) :=
  ∃ i t a u b z, h.node i = none ∧ h.allocate empty = (i,t) ∧
    (binding p.matched.name (text a)).Read t ∧ Arrays.Inserted t i 0 (text a) u ∧
    (binding p.captured.name (text b)).Read u ∧ Arrays.Inserted u i 1 (text b) z ∧
    out = (.normal (.object i),z)

theorem executed (ok : execute p h = some out) : Executed p h out := by
  obtain ⟨a,one,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,put,more⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨b,two,rest⟩ := Assign.bind_some_iff.mp more
  obtain ⟨z,last,done⟩ := Assign.bind_some_iff.mp rest
  exact ⟨_,_,a,u,b,z,h.allocate_fresh empty,rfl,loaded one,Arrays.inserted put,loaded two,
    Arrays.inserted last,(Option.some.inj done).symm⟩

end JsProof.Test262.RegExpCartesian
