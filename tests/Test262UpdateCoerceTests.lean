import Test262Reflexivity
import Test262UpdateCoerce

/-!
Synthetic regressions for method precedence, fallback, uncalled bodies,
exact throws and assertion failures.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UpdateCoerce
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.UpdateCoerce.lexAll
#print axioms JsProof.Test262.UpdateCoerce.parse
#print axioms JsProof.Test262.UpdateCoerce.Program.check
#print axioms JsProof.Test262.UpdateCoerce.own_call
#print axioms JsProof.Test262.UpdateCoerce.fresh_result
#print axioms JsProof.Test262.UpdateCoerce.installed
#print axioms JsProof.Test262.UpdateCoerce.retained
#print axioms JsProof.Test262.UpdateCoerce.expression_value
#print axioms JsProof.Test262.UpdateCoerce.lookup_value
#print axioms JsProof.Test262.UpdateCoerce.trial_iff
#print axioms JsProof.Test262.UpdateCoerce.observed
#print axioms JsProof.Test262.UpdateCoerce.message
#print axioms JsProof.Test262.UpdateCoerce.type_error
#print axioms JsProof.Test262.UpdateCoerce.associate
#print axioms JsProof.Test262.UpdateCoerce.commit_iff
#print axioms JsProof.Test262.UpdateCoerce.ordered_iff
#print axioms JsProof.Test262.UpdateCoerce.selected
#print axioms JsProof.Test262.UpdateCoerce.abrupt
#print axioms JsProof.Test262.UpdateCoerce.one_iff
#print axioms JsProof.Test262.UpdateCoerce.execute_iff
#print axioms JsProof.Test262.UpdateCoerce.Executed.focus
#print axioms JsProof.Test262.UpdateCoerce.Trial.Ordered.normal
#print axioms JsProof.Test262.UpdateCoerce.primitive_no_throw
#print axioms JsProof.Test262.UpdateCoerce.Trial.Ordered.thrown
#print axioms JsProof.Test262.UpdateCoerce.Trial.Ordered.failed

#print axioms JsProof.Test262.UpdateCoerce.run_iff
#print axioms JsProof.Test262.UpdateCoerce.check_iff
#print axioms JsProof.Test262.UpdateCoerce.pass
def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.check
  | _ => false

def object (v text : String) :=
  "var object={valueOf:function(){" ++ v ++ "},toString:function(){" ++ text ++ "}}"

def post (seen next : String) :=
  "\nvar y=object--; if(y!==" ++ seen ++ "){throw new Test262Error('value');}"
    ++ "else {if(object!==" ++ next ++ "){throw new Test262Error('store');}}"

def pre := ";\n if(++object!==8){throw new Test262Error('value');}"
    ++ "else {if(object!==8){throw new Test262Error('write');}}"

def alwaysFail :=
  "}catch(e){if(e==='panic'){throw new Test262Error('bad');}else{throw new Test262Error('error');}}"

theorem primary : accepted ("try{" ++ object "return 7" "throw 'panic'" ++ pre ++ alwaysFail) =
    true := by kernel_rfl
theorem fallback : accepted (object "return {}" "return '-6'" ++ post "-6" "-7") =
    true := by kernel_rfl
theorem own_second : accepted ("var object={toString:function(){return '7';}}" ++ pre) =
    true := by kernel_rfl
theorem big_fallback : accepted (object "return {}" "return 5n" ++ post "5n" "4n") =
    true := by kernel_rfl

def exceptional (v text test : String) :=
  "try{" ++ object v text ++ ";var y=object++;throw new Test262Error('no');}"
    ++ "catch(e){if(" ++ test ++ "){throw new Test262Error('wrong'+(e));}}"

theorem string_throw : accepted
    (exceptional "throw 'primary'" "return 3" "e!=='primary'") = true := by kernel_rfl
theorem failed_both : accepted
    (exceptional "return {}" "return {}" "(e instanceof TypeError)!==true") =
    true := by kernel_rfl
theorem wrong_catch : accepted
    (exceptional "throw 'primary'" "throw 'second'" "e!=='second'") = false := by kernel_rfl
theorem wrong_order : accepted
    (object "return 1" "return 7" ++ pre) = false := by kernel_rfl
theorem bad_store : accepted
    (object "return '3'" "return {}" ++ post "3" "3") = false := by kernel_rfl
theorem newline : accepted
    (object "return /*\n*/ 7" "return 8" ++ pre) = false := by kernel_rfl
end JsProof.Test262.UpdateCoerce
