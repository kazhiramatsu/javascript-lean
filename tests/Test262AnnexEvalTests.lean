import Test262AnnexEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AnnexEval.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false

def localCase (expected : String) :=
  "var updated;(function(){eval('switch(1){' + 'case 1:function f(){return 17;}' + " ++
  "'}\\\nupdated=f;var f=6;');}());assert.sameValue(typeof updated,'function');" ++
  "assert.sameValue(updated()," ++ expected ++ ");"

def globalCase (head : String) :=
  head ++ "('assert.sameValue(f(),3);if(false) function _f(){} else function f(){return 8;}" ++
  "assert.sameValue(f(),8);function f(){return 3;}');"

theorem captured : accepted (localCase "17") = true := by kernel_rfl
theorem indirect : accepted (globalCase "(0,eval)") = true := by kernel_rfl

theorem direct : accepted (globalCase "eval") = true := by kernel_rfl
theorem wrong_capture : accepted (localCase "6") = false := by kernel_rfl
theorem callee_changed : accepted (globalCase "(1,eval)") = false := by kernel_rfl

def initialized (blockPart : String) :=
  "eval('var f=5;assert.sameValue(f,5);" ++ blockPart ++ "');"

theorem singleton : accepted (initialized "{function f(){}}") = true := by kernel_rfl
theorem conditional :
    accepted (initialized "if(true)function f(){}else function _f(){}") = true := by kernel_rfl
theorem false_arm :
    accepted (initialized "if(false);else function f(){}") = true := by kernel_rfl
theorem else_empty :
    accepted (initialized "if(true)function f(){}else;") = true := by kernel_rfl
theorem no_else :
    accepted (initialized "if(true)function f(){}") = true := by kernel_rfl
theorem fallback :
    accepted (initialized "switch(1){default:function f(){}}") = true := by kernel_rfl
theorem malformed_dead_arm :
    accepted (initialized "if(true)function f(){}else function _f(){x();}") = false :=
  by kernel_rfl
theorem malformed_tail :
    accepted (initialized "{function f(){}};" ++ "x();") = false := by kernel_rfl
theorem nested_eval :
    accepted (initialized "{function f(){}}eval(\"x\");") = false := by kernel_rfl
theorem incomplete_literals :
    accepted "eval('assert.sameValue(f,undefined);' + '{function f(){}' );" = false :=
  by kernel_rfl
theorem malformed_chunks :
    accepted "eval('assert.sameValue(f,undefined);{function f(){}}' + );" = false :=
  by kernel_rfl
theorem after_invoke :
    accepted "eval('assert.sameValue(f,undefined);{function f(){}}');f();" = false :=
  by kernel_rfl
theorem inner_return_asi :
    accepted (initialized "{function f(){return\\n7;}}") = false := by kernel_rfl
theorem no_vacuous :
    accepted "eval('{function f(){}}');" = false := by kernel_rfl
theorem strict_banned (src : String) : ¬Pass true src := no_strict src

end JsProof.Test262.AnnexEval.Tests

#print axioms JsProof.Test262.AnnexEval.V
#print axioms JsProof.Test262.AnnexEval.Route
#print axioms JsProof.Test262.AnnexEval.Home
#print axioms JsProof.Test262.AnnexEval.Route.home
#print axioms JsProof.Test262.AnnexEval.Name
#print axioms JsProof.Test262.AnnexEval.Name.spelling
#print axioms JsProof.Test262.AnnexEval.Slot
#print axioms JsProof.Test262.AnnexEval.Slot.spelling
#print axioms JsProof.Test262.AnnexEval.Literal
#print axioms JsProof.Test262.AnnexEval.Literal.value
#print axioms JsProof.Test262.AnnexEval.Form
#print axioms JsProof.Test262.AnnexEval.Form.declarations
#print axioms JsProof.Test262.AnnexEval.Control
#print axioms JsProof.Test262.AnnexEval.Form.control
#print axioms JsProof.Test262.AnnexEval.Control.choose
#print axioms JsProof.Test262.AnnexEval.Form.selected
#print axioms JsProof.Test262.AnnexEval.selects
#print axioms JsProof.Test262.AnnexEval.contains
#print axioms JsProof.Test262.AnnexEval.Block
#print axioms JsProof.Test262.AnnexEval.Source
#print axioms JsProof.Test262.AnnexEval.Test
#print axioms JsProof.Test262.AnnexEval.Probe
#print axioms JsProof.Test262.AnnexEval.Command
#print axioms JsProof.Test262.AnnexEval.Code
#print axioms JsProof.Test262.AnnexEval.Script
#print axioms JsProof.Test262.AnnexEval.Program
#print axioms JsProof.Test262.AnnexEval.Local
#print axioms JsProof.Test262.AnnexEval.Local.read
#print axioms JsProof.Test262.AnnexEval.Local.set
#print axioms JsProof.Test262.AnnexEval.State
#print axioms JsProof.Test262.AnnexEval.own
#print axioms JsProof.Test262.AnnexEval.get
#print axioms JsProof.Test262.AnnexEval.ensure
#print axioms JsProof.Test262.AnnexEval.overwrite
#print axioms JsProof.Test262.AnnexEval.write
#print axioms JsProof.Test262.AnnexEval.ensure_existing
#print axioms JsProof.Test262.AnnexEval.ensure_absent_global
#print axioms JsProof.Test262.AnnexEval.ensure_absent_local
#print axioms JsProof.Test262.AnnexEval.overwrite_iff
#print axioms JsProof.Test262.AnnexEval.global_written
#print axioms JsProof.Test262.AnnexEval.local_written
#print axioms JsProof.Test262.AnnexEval.allocate
#print axioms JsProof.Test262.AnnexEval.lookup
#print axioms JsProof.Test262.AnnexEval.invoke
#print axioms JsProof.Test262.AnnexEval.newly_callable
#print axioms JsProof.Test262.AnnexEval.write_frames
#print axioms JsProof.Test262.AnnexEval.read_write
#print axioms JsProof.Test262.AnnexEval.publish
#print axioms JsProof.Test262.AnnexEval.Installed
#print axioms JsProof.Test262.AnnexEval.publish_iff
#print axioms JsProof.Test262.AnnexEval.BlockFrame
#print axioms JsProof.Test262.AnnexEval.enter
#print axioms JsProof.Test262.AnnexEval.executeBlock
#print axioms JsProof.Test262.AnnexEval.executeBlock_iff
#print axioms JsProof.Test262.AnnexEval.copied
#print axioms JsProof.Test262.AnnexEval.Ordinary
#print axioms JsProof.Test262.AnnexEval.ordinary
#print axioms JsProof.Test262.AnnexEval.legacy
#print axioms JsProof.Test262.AnnexEval.need
#print axioms JsProof.Test262.AnnexEval.bindings
#print axioms JsProof.Test262.AnnexEval.Aliases
#print axioms JsProof.Test262.AnnexEval.bindings_iff
#print axioms JsProof.Test262.AnnexEval.explicitBinding
#print axioms JsProof.Test262.AnnexEval.instantiate
#print axioms JsProof.Test262.AnnexEval.Instantiated
#print axioms JsProof.Test262.AnnexEval.instantiate_iff
#print axioms JsProof.Test262.AnnexEval.functions_precede
#print axioms JsProof.Test262.AnnexEval.read
#print axioms JsProof.Test262.AnnexEval.evaluate
#print axioms JsProof.Test262.AnnexEval.compare
#print axioms JsProof.Test262.AnnexEval.Compared
#print axioms JsProof.Test262.AnnexEval.compare_iff
#print axioms JsProof.Test262.AnnexEval.Outcome
#print axioms JsProof.Test262.AnnexEval.save
#print axioms JsProof.Test262.AnnexEval.saved
#print axioms JsProof.Test262.AnnexEval.blockValue
#print axioms JsProof.Test262.AnnexEval.step
#print axioms JsProof.Test262.AnnexEval.Step
#print axioms JsProof.Test262.AnnexEval.step_iff
#print axioms JsProof.Test262.AnnexEval.carry
#print axioms JsProof.Test262.AnnexEval.run
#print axioms JsProof.Test262.AnnexEval.Trace
#print axioms JsProof.Test262.AnnexEval.run_iff
#print axioms JsProof.Test262.AnnexEval.Trace.unique
#print axioms JsProof.Test262.AnnexEval.probes
#print axioms JsProof.Test262.AnnexEval.claims
#print axioms JsProof.Test262.AnnexEval.Step.count
#print axioms JsProof.Test262.AnnexEval.Trace.count
#print axioms JsProof.Test262.AnnexEval.ensure_count
#print axioms JsProof.Test262.AnnexEval.Aliases.count
#print axioms JsProof.Test262.AnnexEval.Instantiated.count
#print axioms JsProof.Test262.AnnexEval.setup
#print axioms JsProof.Test262.AnnexEval.setup_count
#print axioms JsProof.Test262.AnnexEval.returned
#print axioms JsProof.Test262.AnnexEval.release
#print axioms JsProof.Test262.AnnexEval.global_calls
#print axioms JsProof.Test262.AnnexEval.callEval
#print axioms JsProof.Test262.AnnexEval.Evaluated
#print axioms JsProof.Test262.AnnexEval.eval_iff
#print axioms JsProof.Test262.AnnexEval.Evaluated.count
#print axioms JsProof.Test262.AnnexEval.execute
#print axioms JsProof.Test262.AnnexEval.Execution
#print axioms JsProof.Test262.AnnexEval.execute_iff
#print axioms JsProof.Test262.AnnexEval.total
#print axioms JsProof.Test262.AnnexEval.Execution.count
#print axioms JsProof.Test262.AnnexEval.Execution.unique
#print axioms JsProof.Test262.AnnexEval.check
#print axioms JsProof.Test262.AnnexEval.Observed
#print axioms JsProof.Test262.AnnexEval.check_iff
#print axioms JsProof.Test262.AnnexEval.Reader
#print axioms JsProof.Test262.AnnexEval.literal
#print axioms JsProof.Test262.AnnexEval.functionBody
#print axioms JsProof.Test262.AnnexEval.dummy
#print axioms JsProof.Test262.AnnexEval.conditional
#print axioms JsProof.Test262.AnnexEval.selection
#print axioms JsProof.Test262.AnnexEval.branch
#print axioms JsProof.Test262.AnnexEval.slot
#print axioms JsProof.Test262.AnnexEval.target
#print axioms JsProof.Test262.AnnexEval.argument
#print axioms JsProof.Test262.AnnexEval.message
#print axioms JsProof.Test262.AnnexEval.assertion
#print axioms JsProof.Test262.AnnexEval.command
#print axioms JsProof.Test262.AnnexEval.commands
#print axioms JsProof.Test262.AnnexEval.decode
#print axioms JsProof.Test262.AnnexEval.Complete
#print axioms JsProof.Test262.AnnexEval.complete
#print axioms JsProof.Test262.AnnexEval.pieces
#print axioms JsProof.Test262.AnnexEval.concat
#print axioms JsProof.Test262.AnnexEval.decodeArgument
#print axioms JsProof.Test262.AnnexEval.Decoded
#print axioms JsProof.Test262.AnnexEval.decoded
#print axioms JsProof.Test262.AnnexEval.actual
#print axioms JsProof.Test262.AnnexEval.procedure
#print axioms JsProof.Test262.AnnexEval.globalCall
#print axioms JsProof.Test262.AnnexEval.globalScript
#print axioms JsProof.Test262.AnnexEval.outer
#print axioms JsProof.Test262.AnnexEval.parse
#print axioms JsProof.Test262.AnnexEval.parsed
#print axioms JsProof.Test262.AnnexEval.lex
#print axioms JsProof.Test262.AnnexEval.Pass
#print axioms JsProof.Test262.AnnexEval.pass_sloppy
#print axioms JsProof.Test262.AnnexEval.replay
#print axioms JsProof.Test262.AnnexEval.no_strict
#print axioms JsProof.Test262.AnnexEval.Pass.argument
#print axioms JsProof.Test262.AnnexEval.Tests.captured
#print axioms JsProof.Test262.AnnexEval.Tests.indirect
#print axioms JsProof.Test262.AnnexEval.Tests.direct
#print axioms JsProof.Test262.AnnexEval.Tests.wrong_capture
#print axioms JsProof.Test262.AnnexEval.Tests.callee_changed
#print axioms JsProof.Test262.AnnexEval.Tests.singleton
#print axioms JsProof.Test262.AnnexEval.Tests.conditional
#print axioms JsProof.Test262.AnnexEval.Tests.false_arm
#print axioms JsProof.Test262.AnnexEval.Tests.else_empty
#print axioms JsProof.Test262.AnnexEval.Tests.no_else
#print axioms JsProof.Test262.AnnexEval.Tests.fallback
#print axioms JsProof.Test262.AnnexEval.Tests.malformed_dead_arm
#print axioms JsProof.Test262.AnnexEval.Tests.malformed_tail
#print axioms JsProof.Test262.AnnexEval.Tests.nested_eval
#print axioms JsProof.Test262.AnnexEval.Tests.incomplete_literals
#print axioms JsProof.Test262.AnnexEval.Tests.malformed_chunks
#print axioms JsProof.Test262.AnnexEval.Tests.after_invoke
#print axioms JsProof.Test262.AnnexEval.Tests.inner_return_asi
#print axioms JsProof.Test262.AnnexEval.Tests.no_vacuous
#print axioms JsProof.Test262.AnnexEval.Tests.strict_banned
