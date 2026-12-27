import Test262Reflexivity
import Test262Runtime

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option backward.match.sparseCases false

namespace JsProof.Test262.Runtime

-- The scanner cannot consume the dot in 1.name as a separate token,
-- including in a branch that would never execute.
example : tokenize false "1.name" = none := by kernel_rfl
example : tokenize true "if (1.constructor) {}" = none := by kernel_rfl
example : tokenize true "1.;" = some [⟨.number 1,true⟩,⟨.semi,false⟩] := by kernel_rfl
example : tokenize false "1..x" = tokenize false "1 .x" := by kernel_rfl

-- Syntax, modes and harness availability are independent gates.
example : check .raw "--> not code\nthrow new EvalError('message');" .eval = true := by kernel_rfl
example : check .raw "throw new Test262Error();" .test = false := by kernel_rfl
example : check .sloppy "throw new Test262Error();" .test = true := by kernel_rfl
example : check .strict "throw new Test262Error();" .eval = false := by kernel_rfl
example : check .strict "throw\nnew Test262Error();" .test = false := by kernel_rfl
example : check .strict "throw/*\n*/new TypeError();" .typeError = false := by kernel_rfl
example : check .sloppy "throw new TypeError(); /*" .typeError = false := by kernel_rfl
example : check .sloppy "throw new TypeError(); let x; let x;" .typeError = false := by kernel_rfl
example : check .sloppy "throw new TypeError(); let undefined;" .typeError = false := by kernel_rfl
example : check .strict "throw new TypeError(); let undefined;" .syntaxError = true := by kernel_rfl
example : check .strict "throw new TypeError(); const x;" .typeError = false := by kernel_rfl

-- Check every terminator, including trivia that forces semicolon insertion.
example : check .raw "// a\rthrow new EvalError();" .eval = true := by kernel_rfl
example : check .raw "// a\u2028throw new EvalError();" .eval = true := by kernel_rfl
example : check .raw "// a\u2029throw new EvalError();" .eval = true := by kernel_rfl
example : check .raw "// a throw new EvalError();" .eval = false := by kernel_rfl
example : check .strict "0/**/-->x\nthrow new EvalError();" .eval = false := by kernel_rfl
example : check .strict "0/*\n*/ /**/-->x\nthrow new EvalError();" .eval = true := by kernel_rfl
example : check .strict "var x=1; x=-1 <!--x;\nif(x===-1){throw new TypeError();}" .typeError = true := by kernel_rfl
example : check .strict "var x=[23]\n-->[0];\nif(x[0]===23){throw new TypeError();}" .typeError = true := by kernel_rfl
example : check .strict "var x=2; x+=1; if(x===2){throw new Error();}" .test = false := by kernel_rfl
example : check .strict "var x=2; x+=1; if(x===2){throw new TypeError();}" .typeError = false := by kernel_rfl
example : check .strict "var x=2; x+=1; if(x===3){throw new TypeError();}" .typeError = true := by kernel_rfl
example : check .strict "var x=0; if(x===1 && y===2){throw new TypeError();}" .reference = false := by kernel_rfl
example : check .strict "var x=1; if(x===1 && y===2){throw new TypeError();}" .reference = true := by kernel_rfl
example : check .strict "var x=9007199254740991; x+=1; throw new TypeError();" .typeError = false := by kernel_rfl

-- Resolve before evaluating the RHS. The new property survives the throw.
theorem strict_write :
    run .strict "x=(this.x=5);" = some (abrupt (writeGlobal {} "x" (.integer 5)) .reference) :=
  by kernel_rfl

theorem sloppy_write :
    run .sloppy "x=(this.x=5);" = some (normal (writeGlobal {} "x" (.integer 5))) :=
  by kernel_rfl

example : check .strict "var x; x=(this.x=5);" .reference = false := by kernel_rfl
example : check .strict "let x=2; x=(this.x=5);" .reference = false := by kernel_rfl
example : check .strict "x; let x;" .reference = true := by kernel_rfl
example : check .strict "x; var x;" .reference = false := by kernel_rfl
example : check .sloppy "const x=3; x=4;" .typeError = true := by kernel_rfl
example : check .sloppy "let x=3; {let x=x+1;}" .reference = true := by kernel_rfl
example : check .strict "let x=3; {let y=x+1;}" .reference = false := by kernel_rfl
example : check .strict "{using x=x+1;}" .reference = true := by kernel_rfl
example : check .strict "{using\nx=x+1;}" .reference = false := by kernel_rfl
example : check .strict "{using x=null; x;}" .reference = false := by kernel_rfl
example : check .strict "{using x=1;} throw new TypeError();" .typeError = false := by kernel_rfl
example : check .strict "switch(0){default:class x{}}x;" .reference = true := by kernel_rfl
example : check .strict "switch(0){default:class x{}x;}" .reference = false := by kernel_rfl
example : check .strict "switch(0){default:async function* x(){}}x;" .reference = true := by kernel_rfl
example : check .sloppy "switch(0){default:function x(){}}x;" .reference = false := by kernel_rfl

-- Argument parsing and EvalDeclarationInstantiation occur during outer evaluation.
example : check .strict "eval('var public = 1;');" .syntaxError = true := by kernel_rfl
example : check .sloppy "eval('var public = 1;');" .syntaxError = false := by kernel_rfl
example : check .strict "(0,eval)('var public = 1;');" .syntaxError = false := by kernel_rfl
example : check .sloppy "let x; eval('var x;');" .syntaxError = true := by kernel_rfl
example : check .sloppy "let x; eval('var y;');" .syntaxError = false := by kernel_rfl
example : check .strict "let x; eval('var x;');" .syntaxError = false := by kernel_rfl
example : check .strict "var x; (0,eval)('x=1;x\\u000A++');" .syntaxError = true := by kernel_rfl
example : check .strict "var x; (0,eval)('x=1;x++');" .syntaxError = false := by kernel_rfl
example : check .sloppy "eval('unsupported');" .syntaxError = false := by kernel_rfl

end JsProof.Test262.Runtime

#print axioms JsProof.Test262.Runtime.sound
#print axioms JsProof.Test262.Runtime.Throws.unique
#print axioms JsProof.Test262.Runtime.Throws.not_normal
#print axioms JsProof.Test262.Runtime.Finishes.unique
#print axioms JsProof.Test262.Runtime.execute_iff
#print axioms JsProof.Test262.Runtime.Runs.execute
#print axioms JsProof.Test262.Runtime.Runs.unique
#print axioms JsProof.Test262.Runtime.no_rollback
#print axioms JsProof.Test262.Runtime.global_failure
#print axioms JsProof.Test262.Runtime.run_sound
#print axioms JsProof.Test262.Runtime.tokenize_sound
#print axioms JsProof.Test262.Runtime.tokenize_strict
#print axioms JsProof.Test262.Runtime.Lex.Scanned
#print axioms JsProof.Test262.Runtime.Lex.scan_sound
#print axioms JsProof.Test262.Runtime.Lex.Scanned.covered
#print axioms JsProof.Test262.Runtime.Lex.Scanned.unique
#print axioms JsProof.Test262.Runtime.input_eq
#print axioms JsProof.Test262.Runtime.parse_unique
#print axioms JsProof.Test262.Runtime.Parse.script_unique
#print axioms JsProof.Test262.Runtime.Parse.add_unique
#print axioms JsProof.Test262.Runtime.hasBinding_of_mem
#print axioms JsProof.Test262.Runtime.find_update
#print axioms JsProof.Test262.Runtime.find_other
#print axioms JsProof.Test262.Runtime.inner_tdz
#print axioms JsProof.Test262.Runtime.lexical_tdz
#print axioms JsProof.Test262.Runtime.protected_global
#print axioms JsProof.Test262.Runtime.global_write
#print axioms JsProof.Test262.Runtime.global_frame
#print axioms JsProof.Test262.Runtime.resolves_after_write
#print axioms JsProof.Test262.Runtime.saved_reference
#print axioms JsProof.Test262.Runtime.Dynamic.scanned
#print axioms JsProof.Test262.Runtime.Dynamic.violates_iff
#print axioms JsProof.Test262.Runtime.Dynamic.rejects_iff
#print axioms JsProof.Test262.Runtime.Dynamic.indirect
#print axioms JsProof.Test262.Runtime.exactSum_iff
#print axioms JsProof.Test262.Runtime.shortCircuit
#print axioms JsProof.Test262.Runtime.dynamic_iff
#print axioms JsProof.Test262.Runtime.tdz_initializer
#print axioms JsProof.Test262.Runtime.write_then_throw
#print axioms JsProof.Test262.Runtime.assignment_uses_saved_reference
#print axioms JsProof.Test262.Runtime.leave_restores
#print axioms JsProof.Test262.Runtime.strict_write
#print axioms JsProof.Test262.Runtime.sloppy_write
