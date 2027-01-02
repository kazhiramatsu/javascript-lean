import JModelCommandFile
import Test262Heritage

/-! Constructors, prototype checks and caught throws operate in one world.
A constructor may update the world before throwing. The following statement
must receive that precise world. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.HeritageScript
open Test262 Commands
open Heritage Objects
variable {h z : World} {xs : List Statement} {strict : Bool} {src : String}

theorem single : Implements step Runs :=
  step_iff

theorem sequence_iff : Completes h xs z ↔ Trace step h xs z := by
  apply from_steps single
  · intro a b
    constructor
    · intro ok; cases ok; rfl
    · rintro rfl; exact .done
  · intro a l rest b
    constructor
    · intro ok
      cases ok with
      | next hit tail => exact ⟨_,hit,tail⟩
    · rintro ⟨_,hit,tail⟩; exact .next hit tail

theorem created {xs ys : List Statement} {name : String} {localVar : Option String} {arg}
    (trace : Trace step h (xs ++ .construct ⟨name,arg,.normal localVar⟩ :: ys) z) :
    ∃ w next id, ∃ final : World, ∃ cls body input ready,
      Trace step h xs w ∧ bodyFor w name = some (cls,body) ∧
      evalArg w arg = some (input,ready) ∧ ready.heap.node id = none ∧
      Reach final.heap id cls.proto ∧ Reach final.heap id ready.root.proto ∧
      final.bind id localVar = some next ∧ Trace step next ys z := by
  obtain ⟨w,t,before,hit,after⟩ := at_call.mp trace
  obtain ⟨id,u,c,b,i,r,found,eval,fresh,derived,base,bound⟩ :=
    (step_iff.mp hit).created
  exact ⟨w,t,id,u,c,b,i,r,before,found,eval,fresh,derived,base,bound,after⟩

theorem instance_path {xs ys : List Statement} {name target : String} {positive}
    (trace : Trace step h (xs ++ .instanceOf name target positive :: ys) z) :
    ∃ w id cls proto, Trace step h xs w ∧ Trace step w ys z ∧
      Classes.lookup name w.heap.extra.locals = some id ∧
      Classes.lookup target w.heap.extra.classes = some cls ∧
      fromConstructor w.heap cls.ctor = some proto ∧
      (positive = true ↔ Reach w.heap id proto) := by
  obtain ⟨w,t,before,hit,after⟩ := at_call.mp trace
  obtain ⟨rfl,id,cls,proto,loc,ctor,found,path⟩ := (step_iff.mp hit).instance_path
  exact ⟨_,id,cls,proto,before,after,loc,ctor,found,path⟩

theorem caught {xs ys : List Statement} {name : String} {arg expected}
    (trace : Trace step h (xs ++ .construct ⟨name,arg,.raises expected⟩ :: ys) z) :
    ∃ w next cls body input ready, Trace step h xs w ∧
      bodyFor w name = some (cls,body) ∧ evalArg w arg = some (input,ready) ∧
      linked ready cls = true ∧
      Heritage.construct ready cls.ctor input body = (.error (.thrown expected),next) ∧
      Trace step next ys z := by
  obtain ⟨w,t,before,hit,after⟩ := at_call.mp trace
  obtain ⟨c,b,i,r,found,eval,ok,thrown⟩ := (step_iff.mp hit).caught
  exact ⟨w,t,c,b,i,r,before,found,eval,ok,thrown,after⟩

def Script := File lexAll parse initial Heritage.Program.statements step
  (fun p => builtin p.parent = some p.builtin ∧ p.statements.any Statement.assertion = true)

theorem file : Heritage.Pass strict src ↔ Script strict src := by
  rw [Script,file_iff]
  constructor
  · rintro ⟨ts,p,read,parsed,parent,checked,a,b,init,ran⟩
    exact ⟨ts,p,read,parsed,⟨parent,checked⟩,a,b,init,sequence_iff.mp ran⟩
  · rintro ⟨ts,p,read,parsed,⟨parent,checked⟩,a,b,init,ran⟩
    exact ⟨ts,p,read,parsed,parent,checked,a,b,init,sequence_iff.mpr ran⟩

end JsProof.JSCert.Registered.HeritageScript
