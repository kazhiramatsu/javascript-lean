import Test262DynamicConstructionBody

set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicConstruction
open Objects
open DynamicFunction (Form Scalar dynamicId globalId)
open FunctionInstance (Store Extra)
open DescriptorScripts (V root)

-- The standard layout depends only on the number of parameters.
-- Body evaluation is supplied separately by execute.
def layout (c : Code) : DynamicFunction.Code := ⟨c.formals,.implicit⟩

def initial (c : Code) : Store :=
  ((DynamicFunction.install (layout c)).allocate {prototype := some root}).2

def ops : ConstructorRealm.Ops Extra :=
  ⟨inert,fun _ => some ⟨root,FunctionGate.proto⟩,1⟩
def noBox : Assign.Boxing Extra := fun _ _ => none

theorem installed (c : Code) :
    (initial c).node dynamicId = some (DynamicFunction.dynamicNode (layout c)) ∧
    Get inert (initial c) dynamicId ConstructorRealm.protoKey (.object dynamicId) 1
      (.normal (.object DynamicFunction.prototypeId),initial c) ∧
    FunctionInstance.callable (initial c) dynamicId = true :=
  ⟨rfl,get_iff.mpr rfl,rfl⟩

theorem length (c : Code) :
    (DynamicFunction.dynamicNode (layout c)).own Assign.lengthKey =
      some (DynamicFunction.lengthDesc c.formals.length) := rfl

theorem has_instance (c : Code) :
    HasInstance.ResultOf FunctionInstance.ops (initial c)
      (.object FunctionGate.functionId) (.object dynamicId) (.normal true,initial c) :=
  HasInstance.run_iff.mp rfl

def run (c : Code) (args : List Scalar) : Form → Option (V × Store)
  | .call => do
    let (.object i,h) ← DynamicFunction.bindThis (layout c) | none
    let (.normal v,t) ← execute c args i h | none
    return (v,t)
  | .construct => do
    let (.normal i,t) ← BaseCall.run ops (execute c args) dynamicId (initial c) | none
    return (.object i,t)

def Performed (c : Code) (args : List Scalar) (form : Form) (v : V) (t : Store) : Prop :=
  match form with
  | .call =>
    ArrayCallback.BindsThis noBox globalId (initial c) false .undef (.object globalId)
      (initial c) ∧ Executed c args globalId (initial c) (.normal v,t)
  | .construct =>
    ∃ i u d, ConstructorRealm.Created ops dynamicId (initial c) (.normal i,u) ∧
      Executed c args i u (.normal (.primitive d),t) ∧ v = .object i

theorem performed {c args form v t} (ok : run c args form = some (v,t)) :
    Performed c args form v t := by
  cases form with
  | call =>
    rw [run,DynamicFunction.caller_global] at ok
    obtain ⟨⟨q,u⟩,done,out⟩ := Assign.bind_some_iff.mp
      (show (execute c args globalId (initial c) >>= fun result =>
        match result with
        | (.normal a,b) => some (a,b)
        | _ => none) = some (v,t) from ok)
    cases q with
    | normal =>
      cases out
      exact ⟨ArrayCallback.bindThis_iff.mp rfl,execute_iff.mp done⟩
    | _ => cases out
  | construct =>
    obtain ⟨⟨q,u⟩,made,out⟩ := Assign.bind_some_iff.mp ok
    cases q with
    | normal j =>
      cases out
      obtain ⟨i,w,value,allocated,body,result⟩ := BaseCall.normal_iff.mp made
      have proof := execute_iff.mp body
      obtain ⟨_,_,_,_,_,_,_,_,eq⟩ := proof
      cases eq
      exact ⟨i,w,_,allocated,execute_iff.mp body,congrArg Objects.Value.object result⟩
    | _ => cases out

end JsProof.Test262.DynamicConstruction
