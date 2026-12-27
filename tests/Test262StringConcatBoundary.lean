import Test262StringConcat
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringConcat.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem shadow : accepted "var input={toString:function(){return 'x';},valueOf(){return 7;}}\nvar String='a';\nif(String.concat(input,late)!=='axundefined'){throw new Test262Error('difference'+String.concat(input,late));}\nvar late;" = false := by kernel_rfl

theorem duplicate : accepted "var input={toString:function(){return 'x';},valueOf(){return 7;}}\nvar first='a';\nif(first.concat(input,late)!=='axundefined'){throw new Test262Error('difference'+first.concat(input,late));}\nvar input;" = false := by kernel_rfl

theorem missing : accepted "var input={toString:function(){return 'x';},valueOf(){return 7;}}\nvar first='a';\nif(first.concat(input,late)!=='axundefined'){throw new Test262Error('difference'+first.concat(input,late));}\n" = false := by kernel_rfl

theorem forward : accepted "var input={toString:function(){return 'x';},valueOf(){return 7;}}\nvar first='a';\nif(first.concat(input,late)!=='axundefined'){throw new Test262Error('difference'+first.concat(input,late));}\nvar late=1;" = false := by kernel_rfl

theorem wrong_key : accepted "var input={toString:function(){return 'x';},valueOf(){return 7;}}\nvar first='a';\nif(first.indexOf(input,late)!=='axundefined'){throw new Test262Error('difference'+first.concat(input,late));}\nvar late;" = false := by kernel_rfl

theorem wrong_diagnostic : accepted "var input={toString:function(){return 'x';},valueOf(){return 7;}}\nvar first='a';\nif(first.concat(input,late)!=='axundefined'){throw new Test262Error('difference'+first.slice(input,late));}\nvar late;" = false := by kernel_rfl

theorem injected : accepted "var input={toString:function(){return 'x';},valueOf(){return 7;}}\nvar first='a';\nif(first.concat(input,late)!=='axundefined'){throw new Test262Error('difference'+f()+first.concat(input,late));}\nvar late;" = false := by kernel_rfl

theorem bad_transfer : accepted "var receiver={};receiver.concat=String.prototype.slice;\nif(receiver.concat()!==''){throw new Test262Error('difference'+receiver.concat());}" = false := by kernel_rfl

theorem self_reference : accepted "var input={toString:function(){return input;},valueOf(){return 7;}}\nvar first='a';\nif(first.concat(input,late)!=='axundefined'){throw new Test262Error('difference'+first.concat(input,late));}\nvar late;" = false := by kernel_rfl

theorem change_return : accepted "var input={toString:function(){return 'x';},valueOf(){return\n7;}}\nvar first='a';\nif(first.concat(input,late)!=='axundefined'){throw new Test262Error('difference'+first.concat(input,late));}\nvar late;" = false := by kernel_rfl

theorem no_observation : accepted "var x='a';" = false := by kernel_rfl

theorem extra : accepted "var input={toString:function(){return 'x';},valueOf(){return 7;}}\nvar first='a';\nif(first.concat(input,late)!=='axundefined'){throw new Test262Error('difference'+first.concat(input,late));}\nvar late;debugger;" = false := by kernel_rfl

end JsProof.Test262.StringConcat.Boundary

#print axioms JsProof.Test262.StringConcat.Boundary.shadow
#print axioms JsProof.Test262.StringConcat.Boundary.duplicate
#print axioms JsProof.Test262.StringConcat.Boundary.missing
#print axioms JsProof.Test262.StringConcat.Boundary.forward
#print axioms JsProof.Test262.StringConcat.Boundary.wrong_key
#print axioms JsProof.Test262.StringConcat.Boundary.wrong_diagnostic
#print axioms JsProof.Test262.StringConcat.Boundary.injected
#print axioms JsProof.Test262.StringConcat.Boundary.bad_transfer
#print axioms JsProof.Test262.StringConcat.Boundary.self_reference
#print axioms JsProof.Test262.StringConcat.Boundary.change_return
#print axioms JsProof.Test262.StringConcat.Boundary.no_observation
#print axioms JsProof.Test262.StringConcat.Boundary.extra
