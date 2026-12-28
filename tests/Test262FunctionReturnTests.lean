import Test262FunctionReturn
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.FunctionReturn.Tests

def accepted (mode : Mode) (src : String) : Bool :=
  match lex src with
  | .ok ts => match read mode ts with
    | some task => check task
    | none => false
  | .error _ => false


def evalScript (callFirst : Bool) (expr : String) :=
  let pre := "function FACTORY(){this.id=0;"
  let call := "this.id=func();"
  let body := "eval(\"" ++ expr ++ "\");"
  let before := pre ++ (if callFirst then call ++ body else body ++ call)
  let wrap := "}try{var obj=new FACTORY();"
  before ++ wrap ++
    (if callFirst then "throw new Test262Error('late');}catch(e){if(e instanceof Test262Error)throw e;}"
    else "}catch(e){throw new Test262Error('caught');}")

def code := "function func(){return 'value';}"

theorem before : accepted .both (evalScript true code) = true := by kernel_rfl
theorem after : accepted .sloppy (evalScript false code) = true := by kernel_rfl

theorem noStrict_required : accepted .both (evalScript false code) = false := by kernel_rfl
theorem noStrict_exclusive : accepted .sloppy (evalScript true code) = false := by kernel_rfl
theorem extra_eval : accepted .sloppy (evalScript false (code ++ "func();")) = false := by kernel_rfl
theorem broken_return :
    accepted .sloppy (evalScript false "function func(){return\\n'value';}") = false := by kernel_rfl
theorem no_tail : accepted .both (evalScript true code ++ "var z;") = false := by kernel_rfl

open GeneratorMeta (ascii num)
theorem parameter : Read.dynamic (ascii "arg") (ascii "return ++arg;") = some () := by kernel_rfl
theorem no_second : Read.dynamic (ascii "arg,x") (ascii "return ++arg;") = none := by kernel_rfl
theorem wrong_body : Read.dynamic (ascii "arg") (ascii "return arg++;") = none := by kernel_rfl
theorem escaped : Read.dynamic (ascii "arg") (ascii "return\n++arg;") = none := by kernel_rfl
theorem wrong_increment : check (.step true [] [] 1) = false := by kernel_rfl
theorem wrong_id : check (.assigned 7 8) = false := by kernel_rfl
theorem wrong_suffix : check (.append [] [] [1] [2] [1,2]) = false := by kernel_rfl
theorem expected_suffix : check (.append [] [] [1] [2] [2,1]) = true := by kernel_rfl

theorem sloppy_write :
    ((enter false ["x"] [num 1]).assign "x" (num 2)).argument 0 = num 2 := by kernel_rfl
theorem strict_write :
    ((enter true ["x"] [num 1]).assign "x" (num 2)).argument 0 = num 1 := by kernel_rfl
theorem absent_not_provided :
    ((enter false ["x"] []).assign "x" (num 2)).argument 0 = .undef := by kernel_rfl

theorem captured :
    Capture.evaluate (setup "f" 0) true true [("__GUNC",.undef)] (num 17) = some (num 17) :=
  Capture.identity ..

theorem failure : Factory.completed false (.beforeEval (ascii "gone")) = none := by kernel_rfl


end JsProof.Test262.FunctionReturn.Tests

#print axioms JsProof.Test262.FunctionReturn.Env
#print axioms JsProof.Test262.FunctionReturn.fetch
#print axioms JsProof.Test262.FunctionReturn.slot
#print axioms JsProof.Test262.FunctionReturn.initializeNames
#print axioms JsProof.Test262.FunctionReturn.Frame
#print axioms JsProof.Test262.FunctionReturn.enter
#print axioms JsProof.Test262.FunctionReturn.Frame.get
#print axioms JsProof.Test262.FunctionReturn.Frame.assign
#print axioms JsProof.Test262.FunctionReturn.Frame.argument
#print axioms JsProof.Test262.FunctionReturn.local_first
#print axioms JsProof.Test262.FunctionReturn.untouched
#print axioms JsProof.Test262.FunctionReturn.captured
#print axioms JsProof.Test262.FunctionReturn.mapped
#print axioms JsProof.Test262.FunctionReturn.unmapped
#print axioms JsProof.Test262.FunctionReturn.first
#print axioms JsProof.Test262.FunctionReturn.extra
#print axioms JsProof.Test262.FunctionReturn.supplied
#print axioms JsProof.Test262.FunctionReturn.Code
#print axioms JsProof.Test262.FunctionReturn.Code.names
#print axioms JsProof.Test262.FunctionReturn.Closure
#print axioms JsProof.Test262.FunctionReturn.Closure.run
#print axioms JsProof.Test262.FunctionReturn.inc
#print axioms JsProof.Test262.FunctionReturn.append
#print axioms JsProof.Test262.FunctionReturn.read_argument
#print axioms JsProof.Test262.FunctionReturn.Registry
#print axioms JsProof.Test262.FunctionReturn.State
#print axioms JsProof.Test262.FunctionReturn.World
#print axioms JsProof.Test262.FunctionReturn.reject
#print axioms JsProof.Test262.FunctionReturn.setup
#print axioms JsProof.Test262.FunctionReturn.initial
#print axioms JsProof.Test262.FunctionReturn.readAt
#print axioms JsProof.Test262.FunctionReturn.putAt
#print axioms JsProof.Test262.FunctionReturn.readAt_iff
#print axioms JsProof.Test262.FunctionReturn.putAt_iff
#print axioms JsProof.Test262.FunctionReturn.write
#print axioms JsProof.Test262.FunctionReturn.declare
#print axioms JsProof.Test262.FunctionReturn.bodyAt
#print axioms JsProof.Test262.FunctionReturn.invoke
#print axioms JsProof.Test262.FunctionReturn.fresh_body
#print axioms JsProof.Test262.FunctionReturn.existing_body
#print axioms JsProof.Test262.FunctionReturn.direct
#print axioms JsProof.Test262.FunctionReturn.create
#print axioms JsProof.Test262.FunctionReturn.enters
#print axioms JsProof.Test262.FunctionReturn.finish
#print axioms JsProof.Test262.FunctionReturn.early
#print axioms JsProof.Test262.FunctionReturn.Globals.initialBindings
#print axioms JsProof.Test262.FunctionReturn.Globals.realm
#print axioms JsProof.Test262.FunctionReturn.Globals.store
#print axioms JsProof.Test262.FunctionReturn.Globals.inspect
#print axioms JsProof.Test262.FunctionReturn.Globals.body
#print axioms JsProof.Test262.FunctionReturn.Globals.changed
#print axioms JsProof.Test262.FunctionReturn.Globals.readings
#print axioms JsProof.Test262.FunctionReturn.Globals.separate
#print axioms JsProof.Test262.FunctionReturn.Globals.Tenth
#print axioms JsProof.Test262.FunctionReturn.Globals.Tenth.number
#print axioms JsProof.Test262.FunctionReturn.Globals.Tenth.value
#print axioms JsProof.Test262.FunctionReturn.Globals.Tenth.exact
#print axioms JsProof.Test262.FunctionReturn.Globals.Input
#print axioms JsProof.Test262.FunctionReturn.Globals.Input.fields
#print axioms JsProof.Test262.FunctionReturn.Globals.Input.outputs
#print axioms JsProof.Test262.FunctionReturn.Globals.observe
#print axioms JsProof.Test262.FunctionReturn.Globals.result
#print axioms JsProof.Test262.FunctionReturn.primitiveHead
#print axioms JsProof.Test262.FunctionReturn.returning
#print axioms JsProof.Test262.FunctionReturn.saved
#print axioms JsProof.Test262.FunctionReturn.short
#print axioms JsProof.Test262.FunctionReturn.stop
#print axioms JsProof.Test262.FunctionReturn.stopped
#print axioms JsProof.Test262.FunctionReturn.literalReturn
#print axioms JsProof.Test262.FunctionReturn.replacement
#print axioms JsProof.Test262.FunctionReturn.afterFirst
#print axioms JsProof.Test262.FunctionReturn.discarded
#print axioms JsProof.Test262.FunctionReturn.replaces
#print axioms JsProof.Test262.FunctionReturn.parts
#print axioms JsProof.Test262.FunctionReturn.probe
#print axioms JsProof.Test262.FunctionReturn.outputs
#print axioms JsProof.Test262.FunctionReturn.Escape.Maker
#print axioms JsProof.Test262.FunctionReturn.Escape.Maker.before
#print axioms JsProof.Test262.FunctionReturn.Escape.Maker.body
#print axioms JsProof.Test262.FunctionReturn.Escape.Maker.label
#print axioms JsProof.Test262.FunctionReturn.Escape.Maker.compiled
#print axioms JsProof.Test262.FunctionReturn.Escape.make
#print axioms JsProof.Test262.FunctionReturn.Escape.body
#print axioms JsProof.Test262.FunctionReturn.Escape.built
#print axioms JsProof.Test262.FunctionReturn.Escape.leaves_function
#print axioms JsProof.Test262.FunctionReturn.Escape.observe
#print axioms JsProof.Test262.FunctionReturn.Escape.increment
#print axioms JsProof.Test262.FunctionReturn.Escape.concatenation
#print axioms JsProof.Test262.FunctionReturn.Capture.inner
#print axioms JsProof.Test262.FunctionReturn.Capture.helper
#print axioms JsProof.Test262.FunctionReturn.Capture.make
#print axioms JsProof.Test262.FunctionReturn.Capture.select
#print axioms JsProof.Test262.FunctionReturn.Capture.evaluate
#print axioms JsProof.Test262.FunctionReturn.Capture.resolved
#print axioms JsProof.Test262.FunctionReturn.Capture.later
#print axioms JsProof.Test262.FunctionReturn.Capture.identity
#print axioms JsProof.Test262.FunctionReturn.Factory.Route
#print axioms JsProof.Test262.FunctionReturn.Factory.Route.member
#print axioms JsProof.Test262.FunctionReturn.Factory.Route.answer
#print axioms JsProof.Test262.FunctionReturn.Factory.realm
#print axioms JsProof.Test262.FunctionReturn.Factory.receiver
#print axioms JsProof.Test262.FunctionReturn.Factory.first
#print axioms JsProof.Test262.FunctionReturn.Factory.Pending
#print axioms JsProof.Test262.FunctionReturn.Factory.install
#print axioms JsProof.Test262.FunctionReturn.Factory.evaluate
#print axioms JsProof.Test262.FunctionReturn.Factory.assignMethod
#print axioms JsProof.Test262.FunctionReturn.Factory.prepare
#print axioms JsProof.Test262.FunctionReturn.Factory.resolve
#print axioms JsProof.Test262.FunctionReturn.Factory.after
#print axioms JsProof.Test262.FunctionReturn.Factory.body
#print axioms JsProof.Test262.FunctionReturn.Factory.run
#print axioms JsProof.Test262.FunctionReturn.Factory.declaration
#print axioms JsProof.Test262.FunctionReturn.Factory.injected
#print axioms JsProof.Test262.FunctionReturn.Factory.isolated
#print axioms JsProof.Test262.FunctionReturn.Factory.called_first
#print axioms JsProof.Test262.FunctionReturn.Factory.missing_member
#print axioms JsProof.Test262.FunctionReturn.Factory.local_not_member
#print axioms JsProof.Test262.FunctionReturn.Factory.faulted
#print axioms JsProof.Test262.FunctionReturn.Factory.before_eval
#print axioms JsProof.Test262.FunctionReturn.Factory.strict_eval
#print axioms JsProof.Test262.FunctionReturn.Factory.completed
#print axioms JsProof.Test262.FunctionReturn.Factory.obtained
#print axioms JsProof.Test262.FunctionReturn.Factory.caught
#print axioms JsProof.Test262.FunctionReturn.Factory.caught_errors
#print axioms JsProof.Test262.FunctionReturn.Mode
#print axioms JsProof.Test262.FunctionReturn.Mode.includes
#print axioms JsProof.Test262.FunctionReturn.Program
#print axioms JsProof.Test262.FunctionReturn.Program.mode
#print axioms JsProof.Test262.FunctionReturn.val
#print axioms JsProof.Test262.FunctionReturn.pairRead
#print axioms JsProof.Test262.FunctionReturn.execute
#print axioms JsProof.Test262.FunctionReturn.Program.actual
#print axioms JsProof.Test262.FunctionReturn.Program.required
#print axioms JsProof.Test262.FunctionReturn.obtain_result
#print axioms JsProof.Test262.FunctionReturn.check
#print axioms JsProof.Test262.FunctionReturn.normalized
#print axioms JsProof.Test262.FunctionReturn.check_iff
#print axioms JsProof.Test262.FunctionReturn.mismatch
#print axioms JsProof.Test262.FunctionReturn.direct_excluded
#print axioms JsProof.Test262.FunctionReturn.Read.inner
#print axioms JsProof.Test262.FunctionReturn.Read.Scanned
#print axioms JsProof.Test262.FunctionReturn.Read.scanned
#print axioms JsProof.Test262.FunctionReturn.Read.functionText
#print axioms JsProof.Test262.FunctionReturn.Read.directBody
#print axioms JsProof.Test262.FunctionReturn.Read.direct_body
#print axioms JsProof.Test262.FunctionReturn.Read.increment
#print axioms JsProof.Test262.FunctionReturn.Read.dynamic
#print axioms JsProof.Test262.FunctionReturn.Read.dynamic_body
#print axioms JsProof.Test262.FunctionReturn.Read.evalStmt
#print axioms JsProof.Test262.FunctionReturn.Read.compileStmt
#print axioms JsProof.Test262.FunctionReturn.Read.textAssign
#print axioms JsProof.Test262.FunctionReturn.Read.head
#print axioms JsProof.Test262.FunctionReturn.Read.construct
#print axioms JsProof.Test262.FunctionReturn.Read.guardField
#print axioms JsProof.Test262.FunctionReturn.Read.datum
#print axioms JsProof.Test262.FunctionReturn.Read.primitive
#print axioms JsProof.Test262.FunctionReturn.Read.firstWrite
#print axioms JsProof.Test262.FunctionReturn.Read.literal
#print axioms JsProof.Test262.FunctionReturn.Read.maker
#print axioms JsProof.Test262.FunctionReturn.Read.declaration
#print axioms JsProof.Test262.FunctionReturn.Read.callable
#print axioms JsProof.Test262.FunctionReturn.Read.identity
#print axioms JsProof.Test262.FunctionReturn.Read.naturalAssign
#print axioms JsProof.Test262.FunctionReturn.Read.tenth
#print axioms JsProof.Test262.FunctionReturn.Read.fields
#print axioms JsProof.Test262.FunctionReturn.Read.assignedMethod
#print axioms JsProof.Test262.FunctionReturn.Read.call
#print axioms JsProof.Test262.FunctionReturn.Read.route
#print axioms JsProof.Test262.FunctionReturn.Read.noError
#print axioms JsProof.Test262.FunctionReturn.Read.expectedError
#print axioms JsProof.Test262.FunctionReturn.Read.factory
#print axioms JsProof.Test262.FunctionReturn.lex
#print axioms JsProof.Test262.FunctionReturn.grammar
#print axioms JsProof.Test262.FunctionReturn.read
#print axioms JsProof.Test262.FunctionReturn.read_iff
#print axioms JsProof.Test262.FunctionReturn.Pass
#print axioms JsProof.Test262.FunctionReturn.pass
#print axioms JsProof.Test262.FunctionReturn.pass_both
#print axioms JsProof.Test262.FunctionReturn.replay
#print axioms JsProof.Test262.FunctionReturn.Pass.result
#print axioms JsProof.Test262.FunctionReturn.Pass.sloppy
#print axioms JsProof.Test262.FunctionReturn.Tests.before
#print axioms JsProof.Test262.FunctionReturn.Tests.after
#print axioms JsProof.Test262.FunctionReturn.Tests.noStrict_required
#print axioms JsProof.Test262.FunctionReturn.Tests.noStrict_exclusive
#print axioms JsProof.Test262.FunctionReturn.Tests.extra_eval
#print axioms JsProof.Test262.FunctionReturn.Tests.broken_return
#print axioms JsProof.Test262.FunctionReturn.Tests.no_tail
#print axioms JsProof.Test262.FunctionReturn.Tests.parameter
#print axioms JsProof.Test262.FunctionReturn.Tests.no_second
#print axioms JsProof.Test262.FunctionReturn.Tests.wrong_body
#print axioms JsProof.Test262.FunctionReturn.Tests.escaped
#print axioms JsProof.Test262.FunctionReturn.Tests.wrong_increment
#print axioms JsProof.Test262.FunctionReturn.Tests.wrong_id
#print axioms JsProof.Test262.FunctionReturn.Tests.wrong_suffix
#print axioms JsProof.Test262.FunctionReturn.Tests.expected_suffix
#print axioms JsProof.Test262.FunctionReturn.Tests.sloppy_write
#print axioms JsProof.Test262.FunctionReturn.Tests.strict_write
#print axioms JsProof.Test262.FunctionReturn.Tests.absent_not_provided
#print axioms JsProof.Test262.FunctionReturn.Tests.captured
#print axioms JsProof.Test262.FunctionReturn.Tests.failure
