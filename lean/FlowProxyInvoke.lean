import FlowProxyCreate
import ObjectProxyInvoke

/-! ECMA-262 §§10.5.12–13. The argument values are already fixed by the
caller. Only the selected trap branch allocates a list object, after
GetMethod. Forwarding uses the original receiver or newTarget, including
through an arbitrary chain of absent traps. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy
open Objects.Proxies.Forward (listObject)

/-- The Test262 descriptor layout and the array brand belong to the same
allocation. Later length changes must use ArraySetLength. -/
def argumentsHeap (m : Module) (h : Heap) (args : List Val) : Heap :=
  ArrayStore.append h (listObject (Module.arrayProto m) args)

def withArguments (m : Module) (args : List Val) (next : Nat → Action Val) : Action Val :=
  if args.length ≤ Objects.Arrays.maxLength then
    .read fun s =>
      .write {s with heap := argumentsHeap m s.heap args} (next s.heap.nodes.length)
  else .blocked "proxy argument array too long"

def callTrap (m : Module) (self : Val) (args : List Val) (f handler target : Nat) : Action Val :=
  withArguments m args fun id => trap f handler target [self,.object id]

def invoke (m : Module) (i : Nat) (self : Val) (args : List Val) : Action Val :=
  through m i (key "apply") (fun j => .send (.invoke j self args)) (callTrap m self args)

def objectOnly : Val → Action Val
  | .object i => Act.pure (.object i)
  | _ => Act.stop .typeError

def buildTrap (m : Module) (nt : Nat) (args : List Val) (f handler target : Nat) : Action Val :=
  withArguments m args fun id =>
    Act.bind (trap f handler target [.object id,.object nt]) objectOnly

def forwardNew (m : Module) (nt : Nat) (args : List Val) (target : Nat) : Action Val :=
  Act.bind (Construction.checked m target nt) fun r => Construction.build m r args

def construct (m : Module) (i nt : Nat) (args : List Val) : Action Val :=
  through m i (key "construct") (forwardNew m nt args) (buildTrap m nt args)

end JsProof.Flow.Proxy
