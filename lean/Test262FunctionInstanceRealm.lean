import ObjectHasInstanceWalk
import Test262FunctionGateRead
import Test262BoundSurfaceHeap

/-! A fresh projection of the Function realm for @@hasInstance.
Only a particular throwing getPrototypeOf handler is admitted. The
handler lookup, invocation receiver, target argument, new thrown
identity and intermediate effects are explicit. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionInstance
open Objects
open FunctionGate (proto methodId)
open BoundInvocation (key)
open DescriptorScripts (prototypeKey root)
abbrev V := Objects.Value

inductive Role where
  | intrinsic | factory | getter | poison | trap
  | wrapper (target : ObjectId)

structure Link where
  target : ObjectId
  handler : ObjectId

structure Effect where
  callee : ObjectId
  receiver : V
  args : List V

structure Extra where
  roles : List (ObjectId × Role) := []
  proxies : List (ObjectId × Link) := []
  names : List (String × ObjectId) := []
  effects : List Effect := []
  symbols : Nat := 1

abbrev Store := Heap Extra
def hook : Key := .symbol 0
def method : ObjectId := 6
def errorProto : ObjectId := 7

def initial : Store :=
  let parent := FunctionGate.functionProto.put hook (.data (.object method) false false false)
  let s : Extra := { roles := [(proto,.intrinsic),(FunctionGate.functionId,.intrinsic),
    (methodId .call,.intrinsic),(methodId .apply,.intrinsic),(methodId .bind,.intrinsic),
    (method,.intrinsic)] }
  ⟨[{},parent,FunctionGate.functionWith proto false,FunctionGate.methodNode .call,
    FunctionGate.methodNode .apply,FunctionGate.methodNode .bind,
    {prototype := some proto},{prototype := some root}],s⟩

def role (h : Store) (i : ObjectId) := h.extra.roles.lookup i
def callable (h : Store) (i : ObjectId) := (role h i).isSome
def bound (h : Store) (i : ObjectId) : Option ObjectId :=
  match role h i with
  | some (.wrapper target) => some target
  | _ => none

def raiseError (e : Effect) (h : Store) : Outcome Extra V :=
  let (id,t) := h.allocate {prototype := some errorProto}
  (.throwValue (.object id),{t with extra := {t.extra with effects := e :: t.extra.effects}})

def invoke : Calls Extra := fun i receiver args h =>
  match role h i with
  | some .poison | some .trap => raiseError ⟨i,receiver,args⟩ h
  | some .getter | some .factory => (.normal .undef,h)
  | _ => (.throwValue .undef,h)

def read (h : Store) (i : ObjectId) (k : Key) :=
  Objects.get invoke h i k (.object i) h.nodes.length

def resolves (h : Store) (i : ObjectId) (k : Key) (j : ObjectId) : Option Store := do
  let (.normal (.object f),t) ← read h i k | none
  guard (f == j)
  return t

theorem inherited_method : resolves initial proto hook method = some initial := by rfl
theorem borrowed_method : resolves initial method (key "call") (methodId .call) = some initial := by rfl

def throwingTrap (h : Store) (link : Link) : Option (Outcome Extra (Option ObjectId)) := do
  let (.normal (.object trap),t) ← read h link.handler (key "getPrototypeOf") | none
  let some .trap := role t trap | none
  let (.throwValue err,u) := invoke trap (.object link.handler) [.object link.target] t | none
  return (.throwValue err,u)

theorem trap_effect {h t : Store} {l : Link} {trap : ObjectId}
    (got : read h l.handler (key "getPrototypeOf") = some (.normal (.object trap),t))
    (yes : role t trap = some .trap) :
    ∃ state, throwingTrap h l = some (.throwValue (.object t.nodes.length),state) ∧
      state.extra.effects = ⟨trap,.object l.handler,[.object l.target]⟩ :: t.extra.effects ∧
      state.node t.nodes.length = some {prototype := some errorProto} := by
  unfold throwingTrap
  rw [got]
  dsimp only [Bind.bind,Option.bind,invoke]
  rw [yes]
  exact ⟨_,rfl,rfl,t.node_allocate _⟩

def getParent : HasInstance.Read Extra := fun h i => do
  match h.extra.proxies.lookup i with
  | some link => throwingTrap h link
  | none => return (.normal (← h.node i).prototype,h)

def primary : HasInstance.Ops Extra :=
  ⟨callable,bound,fun _ _ _ => none,fun h i => read h i prototypeKey,
    fun h i p => HasInstance.follow getParent p h.nodes.length h i⟩

def delegate (h : Store) (ctor : ObjectId) (v : V) : Option (Outcome Extra Bool) := do
  let t ← resolves h ctor hook method
  HasInstance.run primary t (.object ctor) v

def ops : HasInstance.Ops Extra := {primary with delegate := delegate}

theorem delegated {h : Store} {i j : ObjectId} {v : V}
    (wrap : role h i = some (.wrapper j)) :
    HasInstance.run ops h (.object i) v = delegate h j v := by
  have active : ops.callable h i = true := by
    change (role h i).isSome = true
    rw [wrap]; rfl
  have target : ops.target h i = some j := by
    change bound h i = _
    rw [bound,wrap]
  exact HasInstance.bound_first active target

theorem path {h : Store} {i p : ObjectId} {out}
    (yes : ops.walk h i p = some out) : HasInstance.Visited getParent p h i out :=
  HasInstance.visited (n := h.nodes.length) yes

end JsProof.Test262.FunctionInstance
