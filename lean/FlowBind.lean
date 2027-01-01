import FlowBindProgram
import FlowProxyOwn
import ObjectBoundForward

/-! The lexical store is shared by getters, bound functions and their
targets. Mutating a public descriptor never changes a bound call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

def BoundFunction.slots (b : BoundFunction) : Objects.BoundForward.Binding :=
  ⟨b.target,b.receiver,b.args⟩

namespace Binding

def register (id : Nat) (b : BoundFunction) (h : Heap) : Heap :=
  {h with extra := {h.extra with bound := (id,b) :: h.extra.bound}}

/-- Static declarations and intrinsic functions have virtual own
metadata. For dynamic functions HasOwnProperty uses the actual object. -/
def active (m : Module) (target : Nat) (receiver : Val) (args : List Val) :
    Ops World Request Slots where
  heap := World.heap
  put := fun s h => {s with heap := h}
  ownLength := fun i o => (Module.callableAt m i).isSome ||
    (o.own Objects.BoundProperties.lengthKey).isSome
  read := Act.readAt m
  publish := fun i name => register i ⟨target,receiver,args,name⟩

/-- BoundFunctionCreate consults [[GetPrototypeOf]] before asking for
an own length descriptor. The handler can change the target in between.
The name is always read, even after a negative descriptor result. -/
def proxy (m : Module) (target : Nat) (receiver : Val) (args : List Val) : Action Nat :=
  Act.bind (Proxy.prototype m target) fun proto =>
    match Objects.Prototypes.decode proto with
    | none => .blocked "invalid bound prototype"
    | some parent => .read fun s =>
      if parent == some 0 then .blocked "bound function directly inheriting Object.prototype"
      else if parent.any (Proxy.exotic s.heap) then .blocked "proxy as prototype"
      else
        let (id,h) := s.heap.allocate {prototype := parent}
        let ops := active m target receiver args
        let len := Objects.BoundProperties.lengthKey
        .write {s with heap := h} (
          Act.bind (Proxy.own m target len) fun d =>
          Act.bind (if d.isSome then Act.readAt m target len else Act.pure .undef)
            (length ops id target args.length))

def externalTarget (m : Module) (h : Heap) (i : Nat) :=
  Proxy.exotic h i && (Module.callableAt m i).isNone

def run (m : Module) (receiver : Val) (args : List Val) : Val → Action Val
  | .object i => .read fun s =>
    if (Module.callableIn m s.heap i).isSome then
      let formed := if externalTarget m s.heap i then proxy m i receiver args
        else create (active m i receiver args) i args.length
      Act.bind formed fun j => Act.pure (.object j)
    else Act.stop .typeError
  | _ => Act.stop .typeError

end Binding
end JsProof.Flow
