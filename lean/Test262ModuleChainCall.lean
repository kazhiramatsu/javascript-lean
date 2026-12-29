import Test262ModuleChainRead
import Test262ModuleMetaHeap
import Test262OptionalAccess
import ObjectCallSequence

/-!
Project the two heaps to the properties used by the expression.
The default import.meta hooks supply an empty null-prototype object.
The Promise and its ordinary prototypes have no "p" property. Neither
receiver has a [[Call]] method. No reaction is installed by these calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleChain
open Objects
open GeneratorMeta (key)

def metadata (owner : String) := ModuleMeta.ensure {} owner

def promiseHeap : Objects.Heap Unit :=
  ⟨[{}, {prototype := some 0,properties := [(key "then",.data (.object 2) true false true)]},
    {}, {prototype := some 1}],()⟩

def frame (owner : String) : Base → Nat × Objects.Heap Unit
  | .metadata => ((metadata owner).1,(metadata owner).2.heap)
  | .promise _ => (3,promiseHeap)

def inert : Objects.Calls Unit := fun _ _ _ h => (.typeError,h)

def ops : Invocation.Operations Unit :=
  {realm := ⟨0,fun _ => none,fun _ _ _ => ()⟩
   get := fun h i k v => Objects.get inert h i k v 4
   callable := fun _ i => i == 2
   call := fun _ _ _ _ => none}

def target (i : Nat) (viaProperty : Bool) : CallSequence.Action Unit CallSequence.Target :=
  if viaProperty then
    CallSequence.reference (fun h => Optional.field inert h (.object i) (key "p") 4) (.object i)
  else fun h => some (.normal ⟨.object i,.undef⟩,h)

theorem field (owner : String) (b : Base) :
    let (i,h) := frame owner b
    Objects.Get inert h i (key "p") (.object i) 4 (.normal .undef,h) := by
  cases b <;> exact Objects.get_iff.mpr rfl

def call (owner : String) (a : Attempt) :=
  let (i,h) := frame owner a.base
  CallSequence.dispatch ops h (target i a.property) []

theorem grouped (owner : String) (b : Base) (p : Bool) :
    call owner ⟨b,true,p⟩ = call owner ⟨b,false,p⟩ := rfl

def Throws (owner : String) (a : Attempt) : Prop :=
  let (i,h) := frame owner a.base
  CallSequence.Dispatched ops h (target i a.property) [] (.typeError,h)

theorem throws (owner : String) (a : Attempt) : Throws owner a := by
  obtain ⟨b,_,p⟩ := a
  cases b <;> cases p <;> exact CallSequence.dispatch_iff.mp rfl

theorem only_type_error (owner : String) (a : Attempt) {out}
    (h : CallSequence.Dispatched ops (frame owner a.base).2
      (target (frame owner a.base).1 a.property) [] out) :
    out = (.typeError,(frame owner a.base).2) :=
  CallSequence.deterministic h (throws owner a)

structure Assertions (owner : String) (cs : List Attempt) : Prop where
  nullPrototype : (metadata owner).2.heap.node (metadata owner).1 = some {}
  sameMeta : ModuleMeta.ensure (metadata owner).2 owner = metadata owner
  failures : ∀ c ∈ cs, Throws owner c

theorem assertions (owner : String) (cs : List Attempt) : Assertions owner cs :=
  ⟨rfl,ModuleMeta.repeated {} owner,fun a _ => throws owner a⟩

end JsProof.Test262.ModuleChain
