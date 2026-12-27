import Test262ScopeEvalFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ScopeEval
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ScopeEval.check
#print axioms JsProof.Test262.ScopeEval.accepts
#print axioms JsProof.Test262.ScopeEval.Success
#print axioms JsProof.Test262.ScopeEval.Pass
#print axioms JsProof.Test262.ScopeEval.parse
#print axioms JsProof.Test262.ScopeEval.lexAll
#print axioms JsProof.Test262.ScopeEval.Activation.run
#print axioms JsProof.Test262.ScopeEval.Inner.parse
#print axioms JsProof.Test262.ScopeEval.Clash
#print axioms JsProof.Test262.ScopeEval.Instantiated
#print axioms JsProof.Test262.ScopeEval.Performed
#print axioms JsProof.Test262.ScopeEval.evaluate
#print axioms JsProof.Test262.ScopeEval.Evaluated
#print axioms JsProof.Test262.ScopeEval.Executed
#print axioms JsProof.Test262.ScopeEval.Caught
#print axioms JsProof.Test262.ScopeEval.Triggered
#print axioms JsProof.Test262.ScopeEval.callback
#print axioms JsProof.Test262.ScopeEval.Conflict.failure
#print axioms JsProof.Test262.ScopeEval.Inner.decoded
#print axioms JsProof.Test262.ScopeEval.Inner.parsed
#print axioms JsProof.Test262.ScopeEval.allowed
#print axioms JsProof.Test262.ScopeEval.parsed
#print axioms JsProof.Test262.ScopeEval.clash_iff
#print axioms JsProof.Test262.ScopeEval.instantiated
#print axioms JsProof.Test262.ScopeEval.performed
#print axioms JsProof.Test262.ScopeEval.no_parse
#print axioms JsProof.Test262.ScopeEval.error_evidence
#print axioms JsProof.Test262.ScopeEval.evaluated
#print axioms JsProof.Test262.ScopeEval.live_probe
#print axioms JsProof.Test262.ScopeEval.strict_isolated
#print axioms JsProof.Test262.ScopeEval.piece_ran
#print axioms JsProof.Test262.ScopeEval.executed
#print axioms JsProof.Test262.ScopeEval.PieceRan.positive
#print axioms JsProof.Test262.ScopeEval.executed_source
#print axioms JsProof.Test262.ScopeEval.caused
#print axioms JsProof.Test262.ScopeEval.name_clash
#print axioms JsProof.Test262.ScopeEval.origin
#print axioms JsProof.Test262.ScopeEval.strict_no_failure
#print axioms JsProof.Test262.ScopeEval.fails_iff
#print axioms JsProof.Test262.ScopeEval.caught
#print axioms JsProof.Test262.ScopeEval.own
#print axioms JsProof.Test262.ScopeEval.method_read
#print axioms JsProof.Test262.ScopeEval.getter_raised
#print axioms JsProof.Test262.ScopeEval.setter_raised
#print axioms JsProof.Test262.ScopeEval.triggered
#print axioms JsProof.Test262.ScopeEval.selected
#print axioms JsProof.Test262.ScopeEval.success
#print axioms JsProof.Test262.ScopeEval.pass
#print axioms JsProof.Test262.ScopeEval.layout
#print axioms JsProof.Test262.ScopeEval.beginning
#print axioms JsProof.Test262.ScopeEval.Tracks.write
#print axioms JsProof.Test262.ScopeEval.Tracks.save
#print axioms JsProof.Test262.ScopeEval.Tracks.localBinding
#print axioms JsProof.Test262.ScopeEval.Tracks.invoke
#print axioms JsProof.Test262.ScopeEval.PieceRan.plain
#print axioms JsProof.Test262.ScopeEval.PieceRan.with_eval
#print axioms JsProof.Test262.ScopeEval.Executed.finish
#print axioms JsProof.Test262.ScopeEval.Executed.timeline
#print axioms JsProof.Test262.ScopeEval.Executed.prediction
#print axioms JsProof.Test262.ScopeEval.Pass.requires_inner

namespace Tests

def checks (required : Modes) (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (check required)

def accepted := checks .sloppy

private def checked (required : Modes) (helpers : Bool) (s : String) : Option Bool := do
  guard (!helpers)
  let .ok ts := lexAll s | none
  let some p := parse ts | none
  return check required p

-- Successful definitions and assertions.
theorem eval_ordinary : checked .sloppy false r#"var target=10;var alpha,beta;function run(one=alpha=function(){return target;},two=(eval("var target=2;"),beta=function(){return target;})){}run();assert.sameValue(alpha(),2);assert.sameValue(beta(),2);"# = some true := by kernel_rfl
theorem eval_generator : checked .sloppy false r#"var target=10;var alpha,beta,gamma;function* run(one=(eval("var target=2;"),alpha=function(){return target;}),two=beta=function(){return target;}){gamma=function(){return target;};}run().next();assert.sameValue(alpha(),2);assert.sameValue(beta(),2);assert.sameValue(gamma(),2);"# = some true := by kernel_rfl
theorem eval_arrow_zero : checked .sloppy false r#"var target=-0;var alpha,beta;((one=alpha=function(){return target;},two=(eval("var target=0;"),beta=function(){return target;}))=>{})();assert.sameValue(alpha(),0);assert.sameValue(beta(),0);"# = some true := by kernel_rfl
theorem eval_generator_method : checked .sloppy false r#"var target=1;var alpha,beta;({*call(one=(eval("var target;"),alpha=function(){return target;}),two=beta=function(){return target;}){}}.call().next());assert.sameValue(alpha(),undefined);assert.sameValue(beta(),undefined);"# = some true := by kernel_rfl
theorem eval_generator_expr : checked .sloppy false r#"var target=null;var alpha,beta;(function*(one=alpha=function(){return target;},two=(eval("var target=false;"),beta=function(){return target;})){}()).next();assert.sameValue(alpha(),false);assert.sameValue(beta(),false);"# = some true := by kernel_rfl
theorem eval_method : checked .sloppy false r#"var target=10;var alpha,beta;({call(one=alpha=function(){return target;},two=(eval("/*only*/var target=2;// trailing"),beta=function(){return target;})){}}.call());assert.sameValue(alpha(),2);assert.sameValue(beta(),2);"# = some true := by kernel_rfl
theorem eval_surrogate : checked .sloppy false r#"var target=10;var alpha,beta;function run(one=alpha=function(){return target;},two=(eval("/*x*/var target = '\\uD800';"),beta=function(){return target;})){}run();assert.sameValue(alpha(),'\uD800');assert.sameValue(beta(),'\uD800');"# = some true := by kernel_rfl
theorem eval_function_clash : checked .sloppy false r#"function operate(){let sample;eval("var sample;");}assert.throws(SyntaxError,function(){operate();});"# = some true := by kernel_rfl
theorem eval_get_clash : checked .sloppy false r#"var box={get slot(){let sample;eval("var /*c*/ sample=2;");}};assert.throws(SyntaxError,function(){box.slot;});"# = some true := by kernel_rfl
theorem eval_set_clash : checked .sloppy false r#"var box={set slot(arg){let sample;eval("var sample;\n");}};assert.throws(SyntaxError,function(){box.slot=null;});"# = some true := by kernel_rfl
theorem eval_gen_method_clash : checked .sloppy false r#"var box={*slot(){let sample;eval("var sample;");}};var it=box.slot();assert.throws(SyntaxError,function(){it.next();});"# = some true := by kernel_rfl
theorem eval_arrow_clash : checked .sloppy false r#"var operate=()=>{let sample;eval("var sample;");};assert.throws(SyntaxError,operate);"# = some true := by kernel_rfl
theorem eval_method_clash : checked .sloppy false r#"var operate={slot(){let sample;eval("var sample;");}}.slot;assert.throws(SyntaxError,operate);"# = some true := by kernel_rfl
theorem eval_inline_clash : checked .sloppy false r#"assert.throws(SyntaxError,function(){let sample;eval("var sample;");});"# = some true := by kernel_rfl
theorem eval_gen_clash : checked .sloppy false r#"function* operate(){let sample;eval("var sample;");}var it=operate();assert.throws(SyntaxError,function(){it.next();});"# = some true := by kernel_rfl
theorem eval_gen_expr_clash : checked .sloppy false r#"var operate=function*(){let sample;eval("var sample;");};var it=operate();assert.throws(SyntaxError,function(){it.next();});"# = some true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
theorem eval_wrong_value : checked .sloppy false r#"var target=10;var alpha,beta;function run(one=alpha=function(){return target;},two=(eval("var target=1;"),beta=function(){return target;})){}run();assert.sameValue(alpha(),3);assert.sameValue(beta(),3);"# = some false := by kernel_rfl
theorem eval_wrong_zero : checked .sloppy false r#"var target=-0;var alpha,beta;function run(one=alpha=function(){return target;},two=(eval("var target=0;"),beta=function(){return target;})){}run();assert.sameValue(alpha(),-0);assert.sameValue(beta(),-0);"# = some false := by kernel_rfl
theorem eval_wrong_boolean : checked .sloppy false r#"var target=10;var alpha,beta;({*call(one=alpha=function(){return target;},two=(eval("var target=false;"),beta=function(){return target;})){}}.call().next());assert.sameValue(alpha(),true);assert.sameValue(beta(),true);"# = some false := by kernel_rfl
theorem eval_return_line : checked .sloppy false r#"var target=10;var alpha,beta;function run(one=alpha=function(){return/*
*/target;},two=(eval("var target=2;"),beta=function(){return/*
*/target;})){}run();assert.sameValue(alpha(),2);assert.sameValue(beta(),2);"# = none := by kernel_rfl
theorem eval_different_var : checked .sloppy false r#"function operate(){let sample;eval("var other;");}assert.throws(SyntaxError,function(){operate();});"# = some false := by kernel_rfl
theorem eval_wrong_set : checked .sloppy false r#"var box={set slot(arg){let sample;eval("var sample;");}};assert.throws(SyntaxError,function(){box.other=null;});"# = none := by kernel_rfl
theorem eval_wrong_get : checked .sloppy false r#"var box={get slot(){let sample;eval("var sample;");}};assert.throws(SyntaxError,function(){box.unknown;});"# = none := by kernel_rfl
theorem eval_wrong_error : checked .sloppy false r#"function operate(){let sample;eval("var sample;");}assert.throws(TypeError,function(){operate();});"# = none := by kernel_rfl
theorem eval_unrelated_var : checked .sloppy false r#"function operate(){let sample;eval("var unrelated=1;");}assert.throws(SyntaxError,function(){operate();});"# = some false := by kernel_rfl

-- Arrow restrictions, malformed bindings and duplicate lexical declarations.
theorem eval_bad_arrow : accepted "var target=10;var alpha,beta;((one=alpha=function(){return target;},two=(eval(\"var target=2;\"),beta=function(){return target;}))/*\n*/=>{})();assert.sameValue(alpha(),2);assert.sameValue(beta(),2);" = false := by kernel_rfl
theorem eval_bad_binding : accepted "var target=10;var alpha,beta;function run(one=alpha=function(){return target;},one=(eval(\"var target=2;\"),beta=function(){return target;})){}run();assert.sameValue(alpha(),2);assert.sameValue(beta(),2);" = false := by kernel_rfl
theorem eval_bad_setter : accepted "var box={set slot(sample){let sample;eval(\"var sample;\");}};assert.throws(SyntaxError,function(){box.slot=null;});" = false := by kernel_rfl
theorem eval_arrow_break : accepted "var operate=()\n=>{let sample;eval(\"var sample;\");};assert.throws(SyntaxError,operate);" = false := by kernel_rfl
theorem eval_bad_params : accepted "var target=10;var alpha,beta;function run(if=alpha=function(){return target;},two=(eval(\"var target=2;\"),beta=function(){return target;})){}run();assert.sameValue(alpha(),2);assert.sameValue(beta(),2);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
theorem eval_outside_1 : accepted "var target=10;var alpha,beta;function run(one=alpha=function(){return target;},two=(eval(\"var target=2;\"),beta=function(){return target;})){}run();assert.sameValue(alpha(),2);assert.sameValue(beta(),2);0;" = false := by kernel_rfl
theorem eval_outside_2 : accepted "var target=10;var alpha,beta;function run(eval=alpha=function(){return target;},two=(eval(\"var target=2;\"),beta=function(){return target;})){}run();assert.sameValue(alpha(),2);assert.sameValue(beta(),2);" = false := by kernel_rfl
theorem eval_outside_3 : accepted "var Object=10;var alpha,beta;function run(one=alpha=function(){return Object;},two=(eval(\"var Object=2;\"),beta=function(){return Object;})){}run();assert.sameValue(alpha(),2);assert.sameValue(beta(),2);" = false := by kernel_rfl
theorem eval_outside_4 : accepted "var target=10;var alpha,beta;function run(one=beta=function(){return target;},two=(eval(\"var target=2;\"),beta=function(){return target;})){}run();assert.sameValue(alpha(),2);assert.sameValue(beta(),2);" = false := by kernel_rfl
theorem eval_outside_5 : accepted "var target=10;var alpha,beta;function run(one=alpha=function(){return target;},two=(eval(\"var target=2; var second;\"),beta=function(){return target;})){}run();assert.sameValue(alpha(),2);assert.sameValue(beta(),2);" = false := by kernel_rfl
theorem eval_outside_6 : accepted "var target=10;var alpha,beta;function run(one=alpha=function(){return target;},two=(eval(\"var target=2n;\"),beta=function(){return target;})){}run();assert.sameValue(alpha(),2);assert.sameValue(beta(),2);" = false := by kernel_rfl
theorem eval_outside_7 : accepted "var target=10;var alpha,beta;function run(one=alpha=function(){return target;},two=(eval(\"var target=2; // α\"),beta=function(){return target;})){}run();assert.sameValue(alpha(),2);assert.sameValue(beta(),2);" = false := by kernel_rfl
theorem eval_outside_8 : accepted "var elsewhere=10;var alpha,beta;function run(one=alpha=function(){return elsewhere;},two=(eval(\"var target=2;\"),beta=function(){return elsewhere;})){}run();assert.sameValue(alpha(),2);assert.sameValue(beta(),2);" = false := by kernel_rfl
theorem eval_outside_9 : accepted "function operate(){let sample;eval(\"var ;\");}assert.throws(SyntaxError,function(){operate();});" = false := by kernel_rfl
theorem eval_outside_10 : accepted "function operate(){let sample;eval(\"let x; let x;\");}assert.throws(SyntaxError,function(){operate();});" = false := by kernel_rfl
theorem eval_outside_11 : accepted "function operate(){let sample;eval(\"var sample; junk !\");}assert.throws(SyntaxError,function(){operate();});" = false := by kernel_rfl
theorem eval_outside_12 : accepted "function operate(){let sample;eval(\"var sample;\u2028var b;\");}assert.throws(SyntaxError,function(){operate();});" = false := by kernel_rfl
theorem eval_outside_13 : accepted "function operate(){let sample;eval(\"throw new SyntaxError();\");}assert.throws(SyntaxError,function(){operate();});" = false := by kernel_rfl
theorem eval_outside_14 : accepted "function operate(){let sample;eval(\"var sample=1+1;\");}assert.throws(SyntaxError,function(){operate();});" = false := by kernel_rfl
theorem eval_outside_15 : accepted "function operate(){let sample;eval(\"var sample; var name;\");}assert.throws(SyntaxError,function(){operate();});" = false := by kernel_rfl
theorem eval_outside_16 : accepted "function operate(){let sample;eval(\"var sample;\\n/*\");}assert.throws(SyntaxError,function(){operate();});" = false := by kernel_rfl
theorem eval_outside_17 : accepted "function operate(){let sample;eval(\"var s\\\\u0061mple;\");}assert.throws(SyntaxError,function(){operate();});" = false := by kernel_rfl
theorem eval_outside_18 : accepted "function operate(){let sample;eval(\"let sample;\");}assert.throws(SyntaxError,function(){operate();});" = false := by kernel_rfl
theorem eval_outside_19 : accepted "function operate(){let sample;eval(\"var sample\");}assert.throws(SyntaxError,function(){operate();});" = false := by kernel_rfl
theorem eval_outside_20 : accepted "function operate(){let sample;var keep;eval(\"var sample;\");}assert.throws(SyntaxError,function(){operate();});" = false := by kernel_rfl
theorem eval_outside_21 : accepted "function operate(){let sample;(0,eval)(\"var sample;\");}assert.throws(SyntaxError,function(){operate();});" = false := by kernel_rfl
theorem eval_outside_22 : accepted "function operate(){let sample;globalThis.eval(\"var sample;\");}assert.throws(SyntaxError,function(){operate();});" = false := by kernel_rfl
theorem eval_outside_23 : accepted "function operate(){let SyntaxError;eval(\"var SyntaxError;\");}assert.throws(SyntaxError,function(){operate();});" = false := by kernel_rfl
theorem eval_outside_24 : accepted "function operate(){let eval;eval(\"var eval;\");}assert.throws(SyntaxError,function(){operate();});" = false := by kernel_rfl


-- Strict eval has an isolated variable record. A change in the expected
-- result must change the verdict even with the same default expression.
theorem eval_strict_own : checks .strict "var target=10;var alpha,beta;function run(one=alpha=function(){return target;},two=(eval(\"var target=2;\"),beta=function(){return target;})){}run();assert.sameValue(alpha(),10);assert.sameValue(beta(),10);" = true := by kernel_rfl
theorem eval_both_not_shared : checks .both "var target=10;var alpha,beta;function run(one=alpha=function(){return target;},two=(eval(\"var target=2;\"),beta=function(){return target;})){}run();assert.sameValue(alpha(),10);assert.sameValue(beta(),10);" = false := by kernel_rfl
theorem eval_same_outer : checks .both "var target=2;var alpha,beta;function run(one=alpha=function(){return target;},two=(eval(\"var target=2;\"),beta=function(){return target;})){}run();assert.sameValue(alpha(),2);assert.sameValue(beta(),2);" = true := by kernel_rfl
theorem eval_strict_not_shared : checks .strict "var target=10;var alpha,beta;function run(one=alpha=function(){return target;},two=(eval(\"var target=2;\"),beta=function(){return target;})){}run();assert.sameValue(alpha(),2);assert.sameValue(beta(),2);" = false := by kernel_rfl
theorem eval_both_clash : checks .both "function operate(){let sample;eval(\"var sample;\");}assert.throws(SyntaxError,function(){operate();});" = false := by kernel_rfl
theorem eval_strict_no_clash : checks .strict "function operate(){let sample;eval(\"var sample;\");}assert.throws(SyntaxError,function(){operate();});" = false := by kernel_rfl

-- A failed parse cannot be used as a dynamic instantiation failure.
def unitCodes (s : String) := (bytes s).map Char.toNat
theorem eval_lexical_conflict : (perform false [[],["x"]] (unitCodes "var x;")).map Plan.place =
    some .syntaxError := by kernel_rfl
theorem eval_isolated_var : (perform true [[],["x"]] (unitCodes "var x;")).map Plan.place =
    some .isolated := by kernel_rfl
theorem eval_caller_var : (perform false [[],["y"]] (unitCodes "var x;")).map Plan.place =
    some .caller := by kernel_rfl
theorem eval_trailing_error : perform false [[],["x"]] (unitCodes "var x; ???") = none := by kernel_rfl
theorem eval_missing_name : perform false [[],["x"]] (unitCodes "var ;") = none := by kernel_rfl

#print axioms JsProof.Test262.ScopeEval.Tests.eval_ordinary
#print axioms JsProof.Test262.ScopeEval.Tests.eval_generator
#print axioms JsProof.Test262.ScopeEval.Tests.eval_arrow_zero
#print axioms JsProof.Test262.ScopeEval.Tests.eval_generator_method
#print axioms JsProof.Test262.ScopeEval.Tests.eval_generator_expr
#print axioms JsProof.Test262.ScopeEval.Tests.eval_method
#print axioms JsProof.Test262.ScopeEval.Tests.eval_surrogate
#print axioms JsProof.Test262.ScopeEval.Tests.eval_function_clash
#print axioms JsProof.Test262.ScopeEval.Tests.eval_get_clash
#print axioms JsProof.Test262.ScopeEval.Tests.eval_set_clash
#print axioms JsProof.Test262.ScopeEval.Tests.eval_gen_method_clash
#print axioms JsProof.Test262.ScopeEval.Tests.eval_arrow_clash
#print axioms JsProof.Test262.ScopeEval.Tests.eval_method_clash
#print axioms JsProof.Test262.ScopeEval.Tests.eval_inline_clash
#print axioms JsProof.Test262.ScopeEval.Tests.eval_gen_clash
#print axioms JsProof.Test262.ScopeEval.Tests.eval_gen_expr_clash
#print axioms JsProof.Test262.ScopeEval.Tests.eval_wrong_value
#print axioms JsProof.Test262.ScopeEval.Tests.eval_wrong_zero
#print axioms JsProof.Test262.ScopeEval.Tests.eval_wrong_boolean
#print axioms JsProof.Test262.ScopeEval.Tests.eval_return_line
#print axioms JsProof.Test262.ScopeEval.Tests.eval_different_var
#print axioms JsProof.Test262.ScopeEval.Tests.eval_wrong_set
#print axioms JsProof.Test262.ScopeEval.Tests.eval_wrong_get
#print axioms JsProof.Test262.ScopeEval.Tests.eval_wrong_error
#print axioms JsProof.Test262.ScopeEval.Tests.eval_unrelated_var
#print axioms JsProof.Test262.ScopeEval.Tests.eval_bad_arrow
#print axioms JsProof.Test262.ScopeEval.Tests.eval_bad_binding
#print axioms JsProof.Test262.ScopeEval.Tests.eval_bad_setter
#print axioms JsProof.Test262.ScopeEval.Tests.eval_arrow_break
#print axioms JsProof.Test262.ScopeEval.Tests.eval_bad_params
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_1
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_2
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_3
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_4
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_5
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_6
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_7
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_8
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_9
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_10
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_11
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_12
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_13
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_14
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_15
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_16
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_17
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_18
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_19
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_20
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_21
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_22
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_23
#print axioms JsProof.Test262.ScopeEval.Tests.eval_outside_24
#print axioms JsProof.Test262.ScopeEval.Tests.eval_strict_own
#print axioms JsProof.Test262.ScopeEval.Tests.eval_both_not_shared
#print axioms JsProof.Test262.ScopeEval.Tests.eval_same_outer
#print axioms JsProof.Test262.ScopeEval.Tests.eval_strict_not_shared
#print axioms JsProof.Test262.ScopeEval.Tests.eval_both_clash
#print axioms JsProof.Test262.ScopeEval.Tests.eval_strict_no_clash
#print axioms JsProof.Test262.ScopeEval.Tests.eval_lexical_conflict
#print axioms JsProof.Test262.ScopeEval.Tests.eval_isolated_var
#print axioms JsProof.Test262.ScopeEval.Tests.eval_caller_var
#print axioms JsProof.Test262.ScopeEval.Tests.eval_trailing_error
#print axioms JsProof.Test262.ScopeEval.Tests.eval_missing_name

end Tests
end JsProof.Test262.ScopeEval
