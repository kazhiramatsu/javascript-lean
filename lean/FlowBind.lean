import FlowBindProgram
import FlowProperty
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

def run (m : Module) (receiver : Val) (args : List Val) : Val → Action Val
  | .object i => .read fun s =>
    if (Module.callableIn m s.heap i).isSome then
      Act.bind (create (active m i receiver args) i args.length) fun j => Act.pure (.object j)
    else Act.stop .typeError
  | _ => Act.stop .typeError

end Binding
end JsProof.Flow
