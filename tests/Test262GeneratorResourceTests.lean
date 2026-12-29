import Test262Reflexivity
import Test262GeneratorResource

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GeneratorResource.Checks
open Objects Values



open ModuleResource (Mode)
example (m : Mode) (b : Bool) : ∃ s, begin m b = some s ∧ s.fr.calls = [] := by
  obtain ⟨s,h,live,_⟩ := initial_wait m b
  exact ⟨_,h,by rw [live];rfl⟩

example : verify false ⟨false,.sync,.sync,true,false,some true,[true,true,false]⟩ =
    true := by kernel_rfl
example : verify false ⟨false,.sync,.async,false,true,some true,[false,false,true]⟩ =
    false := by kernel_rfl
example : verify true ⟨true,.async,.sync,true,false,none,[true,true,true,false]⟩ =
    true := by kernel_rfl
example : verify true ⟨true,.async,.async,false,true,none,[false,false,true,true]⟩ =
    false := by kernel_rfl
example : verify true ⟨true,.sync,.sync,false,true,none,[false,true,true,true]⟩ =
    false := by kernel_rfl

def acceptedBody (s : String) :=
  match lexAll s with
  | .ok ts => (Read.functionBody true ts).isSome
  | _ => false

def fixture (gap : String) :=
  "function*f(){await" ++ gap ++ "using _=resource;yield;await suspendFPromise;}var g=f();"
example : acceptedBody (fixture "/**/") = true := by kernel_rfl
example : acceptedBody (fixture "/*\n*/") = false := by kernel_rfl
example : acceptedBody "function*f(){using\n_=resource;yield;await suspendFPromise;}var g=f();" =
    false := by kernel_rfl

def readDisposer (keyword gap property : String) : Option Bool := do
  let s := "var resource={disposed:true," ++ keyword ++ gap ++
    "[Symbol." ++ property ++ "](){this.disposed=false;}};"
  let .ok ts := lexAll s | none
  let ((k,true,false),[]) ← Read.resource ts | none
  return decide (k = .async)

example : readDisposer "async" "/**/" "asyncDispose" = some true := by kernel_rfl
example : readDisposer "async" " " "disposeAsync" = none := by kernel_rfl
example : readDisposer "async" "/*\n*/" "asyncDispose" = none := by kernel_rfl
example : readDisposer "" "\n" "dispose" = some false := by kernel_rfl

#print axioms JsProof.Objects.Generator.Scope.once
#print axioms JsProof.Objects.Generator.Scope.retained
#print axioms JsProof.Test262.GeneratorResource.lifetime
#print axioms JsProof.Test262.GeneratorResource.captured
#print axioms JsProof.Test262.GeneratorResource.written
#print axioms JsProof.Test262.GeneratorResource.sync_disposed
#print axioms JsProof.Test262.GeneratorResource.synchronous
#print axioms JsProof.Test262.GeneratorResource.done
#print axioms JsProof.Test262.GeneratorResource.sent
#print axioms JsProof.Test262.GeneratorResource.initial_wait
#print axioms JsProof.Test262.GeneratorResource.still_live
#print axioms JsProof.Test262.GeneratorResource.awaits_exit
#print axioms JsProof.Test262.GeneratorResource.completed
#print axioms JsProof.Test262.GeneratorResource.executed
#print axioms JsProof.Test262.GeneratorResource.Pass
#print axioms JsProof.Test262.GeneratorResource.passBoth
end JsProof.Test262.GeneratorResource.Checks
