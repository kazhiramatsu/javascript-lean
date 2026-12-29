import Test262Reflexivity
import Test262GeneratorGoal

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GeneratorGoal.Checks
open Objects Values




open GeneratorMeta (ascii)

def accepts (s : String) (helper := false) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any (check helper)
  | _ => false

theorem noModule (k : Family) :
    SyntaxError k [ascii " import . meta "] .body ∧
    SyntaxError k [ascii " x=import.meta ",[]] .parameters := by
  constructor <;> apply syntax_iff.mp <;> exact ⟨_,rfl⟩

example : ¬ ForbidsMeta .moduleGoal := fun h => h rfl
example : fails .generator [ascii "x=yield"] .combined = false := by kernel_rfl
example : fails .generator [ascii "x=yield",[]] .combined = true := by kernel_rfl
example : fails .generator [ascii "x=yield",ascii "import.meta"] .body = true := by kernel_rfl
example : fails .generator [ascii "x=yield",ascii "import.meta"] .combined = false := by kernel_rfl
example : compile true .ordinary [ascii "x = yield"] = none := by kernel_rfl
example : compile false .ordinary [ascii "import.meta"] = some .denied := rfl
example : compile true .ordinary [ascii "'import.meta'"] = none := by kernel_rfl

example : accepts "assert.throws(SyntaxError,function(){Function('import .meta');});assert.throws(SyntaxError,function(){Function('x= import.meta','');});" = true := by kernel_rfl
example : accepts "var AsyncGenerator=async function*(){}.constructor;assert.throws(SyntaxError,function(){AsyncGenerator('import.meta');});assert.throws(SyntaxError,function(){AsyncGenerator('x=import.meta','');});" = true := by kernel_rfl
example : accepts "var Generator=function*(){}.constructor;assert.throws(SyntaxError,function(){Generator('import.meta');});assert.throws(SyntaxError,function(){Generator('x=import.meta');});" = false := by kernel_rfl
example : accepts "var AsyncFunction=async\nfunction(){}.constructor;assert.throws(SyntaxError,function(){AsyncFunction('import.meta');});assert.throws(SyntaxError,function(){AsyncFunction('x=import.meta','');});" = false := by kernel_rfl
example : accepts "var GeneratorFunction=Object.getPrototypeOf(function*(){}).constructor;GeneratorFunction('a=yield');assert.throws(SyntaxError,function(){GeneratorFunction('a=yield','');});var withinGenerator=function*(){GeneratorFunction('x=yield','');};assert.throws(SyntaxError,function(){withinGenerator().next();});" = true := by kernel_rfl
example : accepts "var GeneratorFunction=getWellKnownIntrinsicObject('%GeneratorFunction%');assert.sameValue(isConstructor(GeneratorFunction),true);new GeneratorFunction();" true = true := by kernel_rfl
example : check false .probe = false := rfl

#print axioms JsProof.Test262.GeneratorGoal.passBoth
#print axioms JsProof.Test262.GeneratorGoal.enters
#print axioms JsProof.Test262.GeneratorGoal.failure_iff
#print axioms JsProof.Test262.GeneratorGoal.Checks.noModule

end JsProof.Test262.GeneratorGoal.Checks
