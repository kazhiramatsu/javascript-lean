import Test262Reflexivity
import Test262SyncEvalParams
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SyncEvalParams.Tests

private def verdict (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse input | return "unsupported"
  let some d := AsyncEvalParams.Inner.parse f.target.text | return "unsupported"
  if let .runs a _ := f then
    if a.position != .absent || d.name != .arguments then return "unsupported"
  if check .strict f || check .both f then return "wrongMode"
  return if check .sloppy f then "sync" else "syncFailure"

private def src_explicit_before := "assert.sameValue(\"arguments\" in this,false);function f(arguments,p=eval(\"var arguments\")){}assert.throws(SyntaxError,f);assert.sameValue(\"arguments\" in this,false);"
theorem explicit_before : verdict src_explicit_before = "sync" := by kernel_rfl

private def src_explicit_after := "assert.sameValue(\"arguments\" in this,false);function *f(p=eval(\"var arguments\"),arguments){}assert.throws(SyntaxError,f);assert.sameValue(\"arguments\" in this,false);"
theorem explicit_after : verdict src_explicit_after = "sync" := by kernel_rfl

private def src_direct_parameter := "assert.sameValue(\"arguments\" in this,false);function f(p=eval(\"var p\")){}assert.throws(SyntaxError,f);assert.sameValue(\"arguments\" in this,false);"
theorem direct_parameter : verdict src_direct_parameter = "sync" := by kernel_rfl

private def src_argument_method := "assert.sameValue(\"arguments\" in this,false);let o={*f(arguments,p=eval(\"var arguments\")){}};assert.throws(SyntaxError,o.f);assert.sameValue(\"arguments\" in this,false);"
theorem argument_method : verdict src_argument_method = "sync" := by kernel_rfl

private def src_arrow_collision := "const oldArguments = globalThis.arguments;const f=(p=eval(\"var arguments\"),q=()=>arguments,arguments)=>{};assert.throws(SyntaxError,f);assert.sameValue(globalThis.arguments,oldArguments);"
theorem arrow_collision : verdict src_arrow_collision = "sync" := by kernel_rfl

private def src_captured_variable := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"),q=()=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem captured_variable : verdict src_captured_variable = "sync" := by kernel_rfl

private def src_captured_lexical := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"),q=()=>arguments)=>{let arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem captured_lexical : verdict src_captured_lexical = "sync" := by kernel_rfl

private def src_captured_function := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"),q=()=>arguments)=>{function arguments(){}assert.sameValue(typeof arguments,\"function\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem captured_function : verdict src_captured_function = "sync" := by kernel_rfl

private def src_captured_direct := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"),q=()=>arguments)=>{assert.sameValue(arguments,\"x\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem captured_direct : verdict src_captured_direct = "sync" := by kernel_rfl

private def src_inner_comments := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"/*a*/var arguments='x';//b\"),q=()=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem inner_comments : verdict src_inner_comments = "sync" := by kernel_rfl

private def src_no_initializer := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments\"),q=()=>arguments)=>{assert.sameValue(typeof arguments,\"undefined\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem no_initializer : verdict src_no_initializer = "sync" := by kernel_rfl

private def src_no_assignment := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments\"),q=()=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem no_assignment : verdict src_no_assignment = "syncFailure" := by kernel_rfl

private def src_wrong_body := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"),q=()=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"x\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem wrong_body : verdict src_wrong_body = "syncFailure" := by kernel_rfl

private def src_wrong_closure := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"),q=()=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"y\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem wrong_closure : verdict src_wrong_closure = "syncFailure" := by kernel_rfl

private def src_wrong_counter := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"),q=()=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,0);assert.sameValue(globalThis.arguments,oldArguments);"
theorem wrong_counter : verdict src_wrong_counter = "syncFailure" := by kernel_rfl

private def src_wrong_type := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"),q=()=>arguments)=>{function arguments(){}assert.sameValue(arguments,\"function\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem wrong_type : verdict src_wrong_type = "syncFailure" := by kernel_rfl

private def src_wrong_error := "assert.sameValue(\"arguments\" in this,false);function f(arguments,p=eval(\"var arguments\")){}assert.throws(TypeError,f);assert.sameValue(\"arguments\" in this,false);"
theorem wrong_error : verdict src_wrong_error = "syncFailure" := by kernel_rfl

private def src_wrong_arrow_error := "const oldArguments = globalThis.arguments;const f=(p=eval(\"var arguments\"),q=()=>arguments,arguments)=>{};assert.throws(ReferenceError,f);assert.sameValue(globalThis.arguments,oldArguments);"
theorem wrong_arrow_error : verdict src_wrong_arrow_error = "syncFailure" := by kernel_rfl

private def src_no_implicit_binding := "const oldArguments = globalThis.arguments;const f=(p=eval(\"var arguments\"),q=()=>arguments)=>{};assert.throws(SyntaxError,f);assert.sameValue(globalThis.arguments,oldArguments);"
theorem no_implicit_binding : verdict src_no_implicit_binding = "syncFailure" := by kernel_rfl

private def src_fresh_eval := "assert.sameValue(\"arguments\" in this,false);function f(arguments,p=eval(\"var local\")){}assert.throws(SyntaxError,f);assert.sameValue(\"arguments\" in this,false);"
theorem fresh_eval : verdict src_fresh_eval = "syncFailure" := by kernel_rfl

private def src_shadowed_eval := "assert.sameValue(\"arguments\" in this,false);function f(eval,p=eval(\"var arguments\")){}assert.throws(SyntaxError,f);assert.sameValue(\"arguments\" in this,false);"
theorem shadowed_eval : verdict src_shadowed_eval = "unsupported" := by kernel_rfl

private def src_duplicate_formal := "const oldArguments = globalThis.arguments;const f=(arguments,p=eval(\"var arguments\"),q=()=>arguments,arguments)=>{};assert.throws(SyntaxError,f);assert.sameValue(globalThis.arguments,oldArguments);"
theorem duplicate_formal : verdict src_duplicate_formal = "unsupported" := by kernel_rfl

private def src_duplicate_lexical := "const oldArguments = globalThis.arguments;let count=0;const f=(arguments,p=eval(\"var arguments='x'\"),q=()=>arguments)=>{let arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem duplicate_lexical : verdict src_duplicate_lexical = "unsupported" := by kernel_rfl

private def src_duplicate_q := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"),q,q=()=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem duplicate_q : verdict src_duplicate_q = "unsupported" := by kernel_rfl

private def src_receiver := "assert.sameValue(\"arguments\" in globalThis,false);function f(arguments,p=eval(\"var arguments\")){}assert.throws(SyntaxError,f);assert.sameValue(\"arguments\" in this,false);"
theorem receiver : verdict src_receiver = "unsupported" := by kernel_rfl

private def src_wrong_key := "assert.sameValue(\"argument\" in this,false);function f(arguments,p=eval(\"var arguments\")){}assert.throws(SyntaxError,f);assert.sameValue(\"arguments\" in this,false);"
theorem wrong_key : verdict src_wrong_key = "unsupported" := by kernel_rfl

private def src_wrong_absence := "assert.sameValue(\"arguments\" in this,true);function f(arguments,p=eval(\"var arguments\")){}assert.throws(SyntaxError,f);assert.sameValue(\"arguments\" in this,false);"
theorem wrong_absence : verdict src_wrong_absence = "unsupported" := by kernel_rfl

private def src_missing_pre := "function f(arguments,p=eval(\"var arguments\")){}assert.throws(SyntaxError,f);assert.sameValue(\"arguments\" in this,false);"
theorem missing_pre : verdict src_missing_pre = "unsupported" := by kernel_rfl

private def src_missing_post := "assert.sameValue(\"arguments\" in this,false);function f(arguments,p=eval(\"var arguments\")){}assert.throws(SyntaxError,f);"
theorem missing_post : verdict src_missing_post = "unsupported" := by kernel_rfl

private def src_wrong_target := "assert.sameValue(\"arguments\" in this,false);function f(arguments,p=eval(\"var arguments\")){}assert.throws(SyntaxError,g);assert.sameValue(\"arguments\" in this,false);"
theorem wrong_target : verdict src_wrong_target = "unsupported" := by kernel_rfl

private def src_indirect_eval := "const oldArguments = globalThis.arguments;let count=0;const f=(p=(0,eval)(\"var arguments='x'\"),q=()=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem indirect_eval : verdict src_indirect_eval = "unsupported" := by kernel_rfl

private def src_outer_strict := "\"use strict\";const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"),q=()=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem outer_strict : verdict src_outer_strict = "unsupported" := by kernel_rfl

private def src_inner_strict := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"'use strict';var arguments='x'\"),q=()=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem inner_strict : verdict src_inner_strict = "unsupported" := by kernel_rfl

private def src_inner_suffix := "assert.sameValue(\"arguments\" in this,false);function f(arguments,p=eval(\"var arguments;throw 0;\")){}assert.throws(SyntaxError,f);assert.sameValue(\"arguments\" in this,false);"
theorem inner_suffix : verdict src_inner_suffix = "unsupported" := by kernel_rfl

private def src_inner_keyword := "assert.sameValue(\"arguments\" in this,false);function f(arguments,p=eval(\"let arguments\")){}assert.throws(SyntaxError,f);assert.sameValue(\"arguments\" in this,false);"
theorem inner_keyword : verdict src_inner_keyword = "unsupported" := by kernel_rfl

private def src_bad_syntax := "assert.sameValue(\"arguments\" in this,false);function f(arguments,p=eval(\"var arguments =\")){}assert.throws(SyntaxError,f);assert.sameValue(\"arguments\" in this,false);"
theorem bad_syntax : verdict src_bad_syntax = "unsupported" := by kernel_rfl

private def src_unsupported_comment := "assert.sameValue(\"arguments\" in this,false);function f(arguments,p=eval(\"/*\")){}assert.throws(SyntaxError,f);assert.sameValue(\"arguments\" in this,false);"
theorem unsupported_comment : verdict src_unsupported_comment = "unsupported" := by kernel_rfl

private def src_not_directive := "assert.sameValue(\"arguments\" in this,false);function f(arguments,p=eval(\"var arguments = self()\")){}assert.throws(SyntaxError,f);assert.sameValue(\"arguments\" in this,false);"
theorem not_directive : verdict src_not_directive = "unsupported" := by kernel_rfl

private def src_wrong_arrow := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"),q=()=>p)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem wrong_arrow : verdict src_wrong_arrow = "unsupported" := by kernel_rfl

private def src_missing_closure := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"))=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem missing_closure : verdict src_missing_closure = "unsupported" := by kernel_rfl

private def src_wrong_q := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"),q=()=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(f(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem wrong_q : verdict src_wrong_q = "unsupported" := by kernel_rfl

private def src_arrow_line := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"),q=()=>arguments)\n=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem arrow_line : verdict src_arrow_line = "unsupported" := by kernel_rfl

private def src_closure_line := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"),q=()/*\n*/=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem closure_line : verdict src_closure_line = "unsupported" := by kernel_rfl

private def src_increment_line := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"),q=()=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count\n++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem increment_line : verdict src_increment_line = "unsupported" := by kernel_rfl

private def src_wrong_increment := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"),q=()=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count+=2;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem wrong_increment : verdict src_wrong_increment = "unsupported" := by kernel_rfl

private def src_counter_init := "const oldArguments = globalThis.arguments;let count=1;const f=(p=eval(\"var arguments='x'\"),q=()=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem counter_init : verdict src_counter_init = "unsupported" := by kernel_rfl

private def src_missing_separator := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"),q=()=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;}f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem missing_separator : verdict src_missing_separator = "unsupported" := by kernel_rfl

private def src_shadow_old := "const oldArguments = f;let count=0;const f=(p=eval(\"var arguments='x'\"),q=()=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem shadow_old : verdict src_shadow_old = "unsupported" := by kernel_rfl

private def src_missing_old := "let count=0;const f=(p=eval(\"var arguments='x'\"),q=()=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem missing_old : verdict src_missing_old = "unsupported" := by kernel_rfl

private def src_missing_guard := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"),q=()=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);"
theorem missing_guard : verdict src_missing_guard = "unsupported" := by kernel_rfl

private def src_missing_call := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"),q=()=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;};assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);"
theorem missing_call : verdict src_missing_call = "unsupported" := by kernel_rfl

private def src_late_write := "const oldArguments = globalThis.arguments;let count=0;const f=(p=eval(\"var arguments='x'\"),q=()=>arguments)=>{var arguments=\"y\";assert.sameValue(arguments,\"y\");assert.sameValue(q(),\"x\");count++;};f();assert.sameValue(count,1);assert.sameValue(globalThis.arguments,oldArguments);globalThis.arguments=1;"
theorem late_write : verdict src_late_write = "unsupported" := by kernel_rfl

private def src_suffix := "assert.sameValue(\"arguments\" in this,false);function f(arguments,p=eval(\"var arguments\")){}assert.throws(SyntaxError,f);assert.sameValue(\"arguments\" in this,false);throw 0;"
theorem suffix : verdict src_suffix = "unsupported" := by kernel_rfl

end JsProof.Test262.SyncEvalParams.Tests

#print axioms JsProof.Test262.SyncEvalParams.Modes
#print axioms JsProof.Test262.SyncEvalParams.Tokens
#print axioms JsProof.Test262.SyncEvalParams.Reader
#print axioms JsProof.Test262.SyncEvalParams.lexAll
#print axioms JsProof.Test262.SyncEvalParams.Text
#print axioms JsProof.Test262.SyncEvalParams.Global
#print axioms JsProof.Test262.SyncEvalParams.Arrow
#print axioms JsProof.Test262.SyncEvalParams.Target
#print axioms JsProof.Test262.SyncEvalParams.Binding
#print axioms JsProof.Test262.SyncEvalParams.Block
#print axioms JsProof.Test262.SyncEvalParams.Program
#print axioms JsProof.Test262.SyncEvalParams.literal
#print axioms JsProof.Test262.SyncEvalParams.Target.text
#print axioms JsProof.Test262.SyncEvalParams.Program.target
#print axioms JsProof.Test262.SyncEvalParams.Read.kind
#print axioms JsProof.Test262.SyncEvalParams.Read.function
#print axioms JsProof.Test262.SyncEvalParams.Read.missing
#print axioms JsProof.Test262.SyncEvalParams.Read.direct
#print axioms JsProof.Test262.SyncEvalParams.Read.params
#print axioms JsProof.Test262.SyncEvalParams.Read.binding
#print axioms JsProof.Test262.SyncEvalParams.Read.same
#print axioms JsProof.Test262.SyncEvalParams.Read.expected
#print axioms JsProof.Test262.SyncEvalParams.Read.block
#print axioms JsProof.Test262.SyncEvalParams.Read.arrow
#print axioms JsProof.Test262.SyncEvalParams.parse
#print axioms JsProof.Test262.SyncEvalParams.parsed
#print axioms JsProof.Test262.SyncEvalParams.Arrow.names
#print axioms JsProof.Test262.SyncEvalParams.Arrow.frame
#print axioms JsProof.Test262.SyncEvalParams.Target.frame
#print axioms JsProof.Test262.SyncEvalParams.Target.interval
#print axioms JsProof.Test262.SyncEvalParams.Target.place
#print axioms JsProof.Test262.SyncEvalParams.Target.instantiated
#print axioms JsProof.Test262.SyncEvalParams.Target.conflict_iff
#print axioms JsProof.Test262.SyncEvalParams.Arrow.slot
#print axioms JsProof.Test262.SyncEvalParams.Arrow.arguments
#print axioms JsProof.Test262.SyncEvalParams.ordinary_arguments
#print axioms JsProof.Test262.SyncEvalParams.Target.parameter
#print axioms JsProof.Test262.SyncEvalParams.Target.fresh
#print axioms JsProof.Test262.SyncEvalParams.Target.not_isolated
#print axioms JsProof.Test262.SyncEvalParams.Cell
#print axioms JsProof.Test262.SyncEvalParams.Cell.from
#print axioms JsProof.Test262.SyncEvalParams.Cell.initialize
#print axioms JsProof.Test262.SyncEvalParams.Region
#print axioms JsProof.Test262.SyncEvalParams.Chain
#print axioms JsProof.Test262.SyncEvalParams.argumentsChain
#print axioms JsProof.Test262.SyncEvalParams.bodyChain
#print axioms JsProof.Test262.SyncEvalParams.Store
#print axioms JsProof.Test262.SyncEvalParams.Target.start
#print axioms JsProof.Test262.SyncEvalParams.Store.allocate
#print axioms JsProof.Test262.SyncEvalParams.Store.capture
#print axioms JsProof.Test262.SyncEvalParams.Store.enter
#print axioms JsProof.Test262.SyncEvalParams.Store.slot
#print axioms JsProof.Test262.SyncEvalParams.Store.read
#print axioms JsProof.Test262.SyncEvalParams.Store.invoke
#print axioms JsProof.Test262.SyncEvalParams.Found
#print axioms JsProof.Test262.SyncEvalParams.found_iff
#print axioms JsProof.Test262.SyncEvalParams.Binding.shadows
#print axioms JsProof.Test262.SyncEvalParams.Store.invoke_stable
#print axioms JsProof.Test262.SyncEvalParams.Store.captured
#print axioms JsProof.Test262.SyncEvalParams.Store.late_value
#print axioms JsProof.Test262.SyncEvalParams.scope
#print axioms JsProof.Test262.SyncEvalParams.body_lookup
#print axioms JsProof.Test262.SyncEvalParams.simultaneous
#print axioms JsProof.Test262.SyncEvalParams.lexical_shadow
#print axioms JsProof.Test262.SyncEvalParams.enter_preserves
#print axioms JsProof.Test262.SyncEvalParams.Entry
#print axioms JsProof.Test262.SyncEvalParams.Target.ready
#print axioms JsProof.Test262.SyncEvalParams.Activation
#print axioms JsProof.Test262.SyncEvalParams.Target.call
#print axioms JsProof.Test262.SyncEvalParams.Target.invoke
#print axioms JsProof.Test262.SyncEvalParams.Target.invoked
#print axioms JsProof.Test262.SyncEvalParams.Target.skipped
#print axioms JsProof.Test262.SyncEvalParams.Target.error_iff
#print axioms JsProof.Test262.SyncEvalParams.ordinary_blocked
#print axioms JsProof.Test262.SyncEvalParams.arrow_started
#print axioms JsProof.Test262.SyncEvalParams.arrow_blocked
#print axioms JsProof.Test262.SyncEvalParams.activation_global
#print axioms JsProof.Test262.SyncEvalParams.Cell.view
#print axioms JsProof.Test262.SyncEvalParams.Stop
#print axioms JsProof.Test262.SyncEvalParams.Receipt
#print axioms JsProof.Test262.SyncEvalParams.afterCount
#print axioms JsProof.Test262.SyncEvalParams.Block.attempt
#print axioms JsProof.Test262.SyncEvalParams.Block.run
#print axioms JsProof.Test262.SyncEvalParams.Block.count
#print axioms JsProof.Test262.SyncEvalParams.Block.ran
#print axioms JsProof.Test262.SyncEvalParams.Block.Expected
#print axioms JsProof.Test262.SyncEvalParams.Receipt.Accepted
#print axioms JsProof.Test262.SyncEvalParams.advanced
#print axioms JsProof.Test262.SyncEvalParams.advanced_shape
#print axioms JsProof.Test262.SyncEvalParams.Accepted
#print axioms JsProof.Test262.SyncEvalParams.accepted_iff
#print axioms JsProof.Test262.SyncEvalParams.Block.attempt_iff
#print axioms JsProof.Test262.SyncEvalParams.Block.count_iff
#print axioms JsProof.Test262.SyncEvalParams.Target.before
#print axioms JsProof.Test262.SyncEvalParams.Target.after
#print axioms JsProof.Test262.SyncEvalParams.initial
#print axioms JsProof.Test262.SyncEvalParams.final_probe
#print axioms JsProof.Test262.SyncEvalParams.Target.observe
#print axioms JsProof.Test262.SyncEvalParams.Target.Expected
#print axioms JsProof.Test262.SyncEvalParams.Target.observe_iff
#print axioms JsProof.Test262.SyncEvalParams.Arrow.finish
#print axioms JsProof.Test262.SyncEvalParams.Arrow.observe
#print axioms JsProof.Test262.SyncEvalParams.Arrow.Expected
#print axioms JsProof.Test262.SyncEvalParams.Arrow.finished
#print axioms JsProof.Test262.SyncEvalParams.approved_iff
#print axioms JsProof.Test262.SyncEvalParams.Arrow.observed
#print axioms JsProof.Test262.SyncEvalParams.Arrow.observe_iff
#print axioms JsProof.Test262.SyncEvalParams.Program.observe
#print axioms JsProof.Test262.SyncEvalParams.Program.Expected
#print axioms JsProof.Test262.SyncEvalParams.Program.Succeeds
#print axioms JsProof.Test262.SyncEvalParams.Program.observe_iff
#print axioms JsProof.Test262.SyncEvalParams.Program.succeeds_iff
#print axioms JsProof.Test262.SyncEvalParams.check
#print axioms JsProof.Test262.SyncEvalParams.check_iff
#print axioms JsProof.Test262.SyncEvalParams.occupied
#print axioms JsProof.Test262.SyncEvalParams.Block.completed
#print axioms JsProof.Test262.SyncEvalParams.Block.completed_exact
#print axioms JsProof.Test262.SyncEvalParams.Collision
#print axioms JsProof.Test262.SyncEvalParams.Completion
#print axioms JsProof.Test262.SyncEvalParams.Program.Evidence
#print axioms JsProof.Test262.SyncEvalParams.Program.evidence
#print axioms JsProof.Test262.SyncEvalParams.Pass
#print axioms JsProof.Test262.SyncEvalParams.pass
#print axioms JsProof.Test262.SyncEvalParams.pass_iff
#print axioms JsProof.Test262.SyncEvalParams.Pass.evidence
#print axioms JsProof.Test262.SyncEvalParams.Tests.explicit_before
#print axioms JsProof.Test262.SyncEvalParams.Tests.explicit_after
#print axioms JsProof.Test262.SyncEvalParams.Tests.direct_parameter
#print axioms JsProof.Test262.SyncEvalParams.Tests.argument_method
#print axioms JsProof.Test262.SyncEvalParams.Tests.arrow_collision
#print axioms JsProof.Test262.SyncEvalParams.Tests.captured_variable
#print axioms JsProof.Test262.SyncEvalParams.Tests.captured_lexical
#print axioms JsProof.Test262.SyncEvalParams.Tests.captured_function
#print axioms JsProof.Test262.SyncEvalParams.Tests.captured_direct
#print axioms JsProof.Test262.SyncEvalParams.Tests.inner_comments
#print axioms JsProof.Test262.SyncEvalParams.Tests.no_initializer
#print axioms JsProof.Test262.SyncEvalParams.Tests.no_assignment
#print axioms JsProof.Test262.SyncEvalParams.Tests.wrong_body
#print axioms JsProof.Test262.SyncEvalParams.Tests.wrong_closure
#print axioms JsProof.Test262.SyncEvalParams.Tests.wrong_counter
#print axioms JsProof.Test262.SyncEvalParams.Tests.wrong_type
#print axioms JsProof.Test262.SyncEvalParams.Tests.wrong_error
#print axioms JsProof.Test262.SyncEvalParams.Tests.wrong_arrow_error
#print axioms JsProof.Test262.SyncEvalParams.Tests.no_implicit_binding
#print axioms JsProof.Test262.SyncEvalParams.Tests.fresh_eval
#print axioms JsProof.Test262.SyncEvalParams.Tests.shadowed_eval
#print axioms JsProof.Test262.SyncEvalParams.Tests.duplicate_formal
#print axioms JsProof.Test262.SyncEvalParams.Tests.duplicate_lexical
#print axioms JsProof.Test262.SyncEvalParams.Tests.duplicate_q
#print axioms JsProof.Test262.SyncEvalParams.Tests.receiver
#print axioms JsProof.Test262.SyncEvalParams.Tests.wrong_key
#print axioms JsProof.Test262.SyncEvalParams.Tests.wrong_absence
#print axioms JsProof.Test262.SyncEvalParams.Tests.missing_pre
#print axioms JsProof.Test262.SyncEvalParams.Tests.missing_post
#print axioms JsProof.Test262.SyncEvalParams.Tests.wrong_target
#print axioms JsProof.Test262.SyncEvalParams.Tests.indirect_eval
#print axioms JsProof.Test262.SyncEvalParams.Tests.outer_strict
#print axioms JsProof.Test262.SyncEvalParams.Tests.inner_strict
#print axioms JsProof.Test262.SyncEvalParams.Tests.inner_suffix
#print axioms JsProof.Test262.SyncEvalParams.Tests.inner_keyword
#print axioms JsProof.Test262.SyncEvalParams.Tests.bad_syntax
#print axioms JsProof.Test262.SyncEvalParams.Tests.unsupported_comment
#print axioms JsProof.Test262.SyncEvalParams.Tests.not_directive
#print axioms JsProof.Test262.SyncEvalParams.Tests.wrong_arrow
#print axioms JsProof.Test262.SyncEvalParams.Tests.missing_closure
#print axioms JsProof.Test262.SyncEvalParams.Tests.wrong_q
#print axioms JsProof.Test262.SyncEvalParams.Tests.arrow_line
#print axioms JsProof.Test262.SyncEvalParams.Tests.closure_line
#print axioms JsProof.Test262.SyncEvalParams.Tests.increment_line
#print axioms JsProof.Test262.SyncEvalParams.Tests.wrong_increment
#print axioms JsProof.Test262.SyncEvalParams.Tests.counter_init
#print axioms JsProof.Test262.SyncEvalParams.Tests.missing_separator
#print axioms JsProof.Test262.SyncEvalParams.Tests.shadow_old
#print axioms JsProof.Test262.SyncEvalParams.Tests.missing_old
#print axioms JsProof.Test262.SyncEvalParams.Tests.missing_guard
#print axioms JsProof.Test262.SyncEvalParams.Tests.missing_call
#print axioms JsProof.Test262.SyncEvalParams.Tests.late_write
#print axioms JsProof.Test262.SyncEvalParams.Tests.suffix
