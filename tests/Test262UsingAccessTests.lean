import Test262Reflexivity
import Test262UsingAccess

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.UsingAccess.Checks
open Objects Values






def orderCase (x : Outcome) (qs : List Text) : Program :=
  ⟨true,false,.double x [65] [66],.order qs⟩

example : verify 2 (orderCase (.nullish false) [[65],[66]]) = true := by kernel_rfl
example : verify 2 (orderCase .method [[65]]) = true := by kernel_rfl
example : verify 2 (orderCase .method [[65],[66]]) = false := by kernel_rfl
example : verify 2 (orderCase (.nullish true) [[66],[65]]) = false := by kernel_rfl
example : verify 1 (orderCase .method [[65]]) = false := by kernel_rfl
example : verify 0 ⟨false,false,.counted .sync,.times 1⟩ = true := by kernel_rfl
example : verify 1 ⟨true,false,.counted .async,.times 2⟩ = false := by kernel_rfl
example : verify 1 ⟨true,false,.counted .async,.times 1⟩ = true := by kernel_rfl
example : verify 1 ⟨true,false,.single .async false (.write false),.changed true⟩ = true :=
  by kernel_rfl
example : verify 1 ⟨true,false,.single .sync false .identity,.before⟩ = true := by kernel_rfl

def input (gap : String) : String :=
  "var resource={disposed:false,get [Symbol.dispose](){return" ++ gap ++
  "function(){this.disposed=true;};}};function f(){using _=resource;}f();" ++
  "assert.sameValue(resource.disposed,true,'ok');"

def accepted (text : String) :=
  match lexAll text with
  | .ok ts => (parse ts).any (verify 0)
  | _ => false

example : accepted (input " ") = true := by kernel_rfl
example : accepted (input "/*\n*/") = false := by kernel_rfl
def onlyInner : Program := ⟨false,false,.single .sync false .identity,.before⟩
example : onlyInner.scriptResult true = GeneratorMeta.str "use strict" := rfl
example : onlyInner.scriptResult false = .undef := rfl
example : Program.scriptResult {onlyInner with functionScope:=true} true = .undef := rfl
#print axioms JsProof.Test262.UsingAccess.getter_effect
#print axioms JsProof.Test262.UsingAccess.passBoth
end JsProof.Test262.UsingAccess.Checks
