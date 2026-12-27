import Test262AssignmentPattern
import Test262Reflexivity

/-!
Two source keys and negative controls around the second pattern.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentPattern
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 4096
#print axioms JsProof.Test262.AssignmentPattern.lexAll
#print axioms JsProof.Test262.AssignmentPattern.parse
#print axioms JsProof.Test262.AssignmentPattern.Program.both
#print axioms JsProof.Test262.AssignmentPattern.own_field
#print axioms JsProof.Test262.AssignmentPattern.pair_iff
#print axioms JsProof.Test262.AssignmentPattern.assign_iff
#print axioms JsProof.Test262.AssignmentPattern.run_iff
#print axioms JsProof.Test262.AssignmentPattern.check_iff
#print axioms JsProof.Test262.AssignmentPattern.Passed.unique
#print axioms JsProof.Test262.AssignmentPattern.pass
#print axioms JsProof.Test262.AssignmentPattern.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def check (name second expected : String) :=
  let initial := "var value=Object.defineProperty({},'" ++ name ++ "',{value:7});var result,x,y;"
  let pattern := "{" ++ name ++ ":x," ++ name ++ ":y}=value"
  let observe := "assert.sameValue(result,value);assert.sameValue(x,7,'x');assert.sameValue(y,"
  initial ++ "result=" ++ pattern ++ ";" ++ observe ++ "7,'y');result=x=y=null;result=({" ++
    name ++ ":x," ++ second ++ ":y}=value);" ++ observe ++ expected ++ ");"

theorem own_proto : accepted (check "__proto__" "__proto__" "7") = true := by kernel_rfl
theorem data_property : accepted (check "p" "'p'" "7") = true := by kernel_rfl
theorem other_key : accepted (check "p" "q" "7") = false := by kernel_rfl
theorem wrong_second : accepted (check "p" "p" "null") = false := by kernel_rfl
theorem trailing : accepted (check "p" "p" "7" ++ "y=4;") = false := by kernel_rfl
end JsProof.Test262.AssignmentPattern
