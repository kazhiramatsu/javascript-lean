import Test262EvalGlobal
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.EvalGlobal.Tests

open FunctionAccess (Mode)

def accepts (helper : Bool) (mode : Mode) (src : String) : Bool :=
  match lex src with
  | .ok ts => match read helper mode ts with
    | some p => check p
    | none => false
  | .error _ => false

def fresh (answer : String) :=
  "var initial = null; eval('initial = f; function f(){return 41;}');" ++
  "verifyProperty(this,'f',{writable:true,enumerable:true,configurable:true,});" ++
  "assert.sameValue(typeof initial,'function');assert.sameValue(initial()," ++ answer ++ ");"

theorem survivesRemoval : accepts true .sloppy (fresh "41") = true := by kernel_rfl

def changed (start : String) :=
  "var initial;var x=411;(0,eval)('initial=x;var x=88;');" ++
  "verifyProperty(this,'x',{value:88,writable:true,enumerable:true,configurable:false,});" ++
  "assert.sameValue(initial," ++ start ++ ");"

theorem oldCell : accepts true .both (changed "411") = true := by kernel_rfl
theorem wrongReturn : accepts true .sloppy (fresh "40") = false := by kernel_rfl

theorem lateRead : accepts true .both (changed "88") = false := by kernel_rfl

theorem wrongHarness : accepts false .sloppy (fresh "41") = false := by kernel_rfl

theorem wrongMode : accepts true .both (fresh "41") = false := by kernel_rfl

def duplicate (name : String) :=
  "var initial;(0,eval)('initial=f;function f(){return \"a\";} function f(){return \"b\";}');" ++
  "assert.sameValue(initial(),'" ++ name ++ "','initial value');" ++
  "assert.sameValue(f(),'b','value following declaration evaluation');"

theorem lastDeclaration : accepts false .both (duplicate "b") = true := by kernel_rfl

theorem firstDeclaration : accepts false .both (duplicate "a") = false := by kernel_rfl

theorem helperMismatch : accepts true .both (duplicate "b") = false := by kernel_rfl

def propertyCase (cfg : String) :=
  "var initial;Object.defineProperty(this,'f',{enumerable:true,writable:true,configurable:false});" ++
  "eval('initial=f;function f(){return 49;}');" ++
  "verifyProperty(this,'f',{writable:true,enumerable:true,configurable:" ++ cfg ++ "});" ++
  "assert.sameValue(typeof initial,'function');assert.sameValue(initial(),49);"

theorem fixedData : accepts true .sloppy (propertyCase "false") = true := by kernel_rfl

theorem lostAttributes : accepts true .sloppy (propertyCase "true") = false := by kernel_rfl

theorem interruptedReturn :
    inner (GeneratorMeta.ascii "initial=f;function f(){return\n49;}") = none := by kernel_rfl

theorem unmatchedTail :
    inner (GeneratorMeta.ascii "initial=x;var x=2;x=3;") = none := by kernel_rfl

theorem rejectsTrailing : accepts true .sloppy (fresh "41" ++ "f();") = false := by kernel_rfl

end JsProof.Test262.EvalGlobal.Tests

#print axioms JsProof.Test262.EvalGlobal.project
#print axioms JsProof.Test262.EvalGlobal.Projection
#print axioms JsProof.Test262.EvalGlobal.project_iff
#print axioms JsProof.Test262.EvalGlobal.write
#print axioms JsProof.Test262.EvalGlobal.Written
#print axioms JsProof.Test262.EvalGlobal.write_iff
#print axioms JsProof.Test262.EvalGlobal.Written.frame
#print axioms JsProof.Test262.EvalGlobal.redefining
#print axioms JsProof.Test262.EvalGlobal.fields
#print axioms JsProof.Test262.EvalGlobal.publish
#print axioms JsProof.Test262.EvalGlobal.Published
#print axioms JsProof.Test262.EvalGlobal.publish_iff
#print axioms JsProof.Test262.EvalGlobal.Published.frame
#print axioms JsProof.Test262.EvalGlobal.Published.fixed
#print axioms JsProof.Test262.EvalGlobal.Published.configurable
#print axioms JsProof.Test262.EvalGlobal.Code
#print axioms JsProof.Test262.EvalGlobal.Code.name
#print axioms JsProof.Test262.EvalGlobal.Code.declarations
#print axioms JsProof.Test262.EvalGlobal.Code.selected
#print axioms JsProof.Test262.EvalGlobal.Code.helper
#print axioms JsProof.Test262.EvalGlobal.literal
#print axioms JsProof.Test262.EvalGlobal.parseInner
#print axioms JsProof.Test262.EvalGlobal.inner
#print axioms JsProof.Test262.EvalGlobal.Recovered
#print axioms JsProof.Test262.EvalGlobal.recovered
#print axioms JsProof.Test262.EvalGlobal.decode
#print axioms JsProof.Test262.EvalGlobal.Attributes
#print axioms JsProof.Test262.EvalGlobal.Attributes.fields
#print axioms JsProof.Test262.EvalGlobal.Prior
#print axioms JsProof.Test262.EvalGlobal.Claim
#print axioms JsProof.Test262.EvalGlobal.Scenario
#print axioms JsProof.Test262.EvalGlobal.Program
#print axioms JsProof.Test262.EvalGlobal.lex
#print axioms JsProof.Test262.EvalGlobal.Read.setup
#print axioms JsProof.Test262.EvalGlobal.Read.descriptor
#print axioms JsProof.Test262.EvalGlobal.Read.verify
#print axioms JsProof.Test262.EvalGlobal.Read.checked
#print axioms JsProof.Test262.EvalGlobal.Read.result
#print axioms JsProof.Test262.EvalGlobal.Read.answer
#print axioms JsProof.Test262.EvalGlobal.Read.fits
#print axioms JsProof.Test262.EvalGlobal.Read.start
#print axioms JsProof.Test262.EvalGlobal.Read.script
#print axioms JsProof.Test262.EvalGlobal.Read.admitted
#print axioms JsProof.Test262.EvalGlobal.read
#print axioms JsProof.Test262.EvalGlobal.read_iff
#print axioms JsProof.Test262.EvalGlobal.argument
#print axioms JsProof.Test262.EvalGlobal.declare
#print axioms JsProof.Test262.EvalGlobal.create
#print axioms JsProof.Test262.EvalGlobal.created
#print axioms JsProof.Test262.EvalGlobal.reserve
#print axioms JsProof.Test262.EvalGlobal.begin
#print axioms JsProof.Test262.EvalGlobal.definitions
#print axioms JsProof.Test262.EvalGlobal.choose
#print axioms JsProof.Test262.EvalGlobal.last_binding
#print axioms JsProof.Test262.EvalGlobal.selected
#print axioms JsProof.Test262.EvalGlobal.instantiate
#print axioms JsProof.Test262.EvalGlobal.created_function
#print axioms JsProof.Test262.EvalGlobal.preserved_var
#print axioms JsProof.Test262.EvalGlobal.fresh_var
#print axioms JsProof.Test262.EvalGlobal.initializeVar
#print axioms JsProof.Test262.EvalGlobal.gate
#print axioms JsProof.Test262.EvalGlobal.evaluate
#print axioms JsProof.Test262.EvalGlobal.engine
#print axioms JsProof.Test262.EvalGlobal.Evaluated
#print axioms JsProof.Test262.EvalGlobal.evaluate_iff
#print axioms JsProof.Test262.EvalGlobal.Evaluated.before_initializer
#print axioms JsProof.Test262.EvalGlobal.Evaluated.duplicate
#print axioms JsProof.Test262.EvalGlobal.attributes
#print axioms JsProof.Test262.EvalGlobal.surviving
#print axioms JsProof.Test262.EvalGlobal.probe
#print axioms JsProof.Test262.EvalGlobal.Probed
#print axioms JsProof.Test262.EvalGlobal.probe_iff
#print axioms JsProof.Test262.EvalGlobal.Probed.deleted
#print axioms JsProof.Test262.EvalGlobal.Probed.fixed
#print axioms JsProof.Test262.EvalGlobal.scalar
#print axioms JsProof.Test262.EvalGlobal.verify
#print axioms JsProof.Test262.EvalGlobal.Validated
#print axioms JsProof.Test262.EvalGlobal.verify_iff
#print axioms JsProof.Test262.EvalGlobal.Validated.frame
#print axioms JsProof.Test262.EvalGlobal.Checks
#print axioms JsProof.Test262.EvalGlobal.checks
#print axioms JsProof.Test262.EvalGlobal.checks_iff
#print axioms JsProof.Test262.EvalGlobal.duplicate_agree
#print axioms JsProof.Test262.EvalGlobal.Scenario.strict
#print axioms JsProof.Test262.EvalGlobal.run
#print axioms JsProof.Test262.EvalGlobal.Witness
#print axioms JsProof.Test262.EvalGlobal.run_iff
#print axioms JsProof.Test262.EvalGlobal.Witness.saved_callable
#print axioms JsProof.Test262.EvalGlobal.Witness.delivered
#print axioms JsProof.Test262.EvalGlobal.works
#print axioms JsProof.Test262.EvalGlobal.Observed
#print axioms JsProof.Test262.EvalGlobal.works_iff
#print axioms JsProof.Test262.EvalGlobal.check
#print axioms JsProof.Test262.EvalGlobal.check_iff
#print axioms JsProof.Test262.EvalGlobal.Pass
#print axioms JsProof.Test262.EvalGlobal.pass
#print axioms JsProof.Test262.EvalGlobal.pass_both
#print axioms JsProof.Test262.EvalGlobal.replay
#print axioms JsProof.Test262.EvalGlobal.Pass.effects
#print axioms JsProof.Test262.EvalGlobal.Tests.survivesRemoval
#print axioms JsProof.Test262.EvalGlobal.Tests.oldCell
#print axioms JsProof.Test262.EvalGlobal.Tests.wrongReturn
#print axioms JsProof.Test262.EvalGlobal.Tests.lateRead
#print axioms JsProof.Test262.EvalGlobal.Tests.wrongHarness
#print axioms JsProof.Test262.EvalGlobal.Tests.wrongMode
#print axioms JsProof.Test262.EvalGlobal.Tests.lastDeclaration
#print axioms JsProof.Test262.EvalGlobal.Tests.firstDeclaration
#print axioms JsProof.Test262.EvalGlobal.Tests.helperMismatch
#print axioms JsProof.Test262.EvalGlobal.Tests.fixedData
#print axioms JsProof.Test262.EvalGlobal.Tests.lostAttributes
#print axioms JsProof.Test262.EvalGlobal.Tests.interruptedReturn
#print axioms JsProof.Test262.EvalGlobal.Tests.unmatchedTail
#print axioms JsProof.Test262.EvalGlobal.Tests.rejectsTrailing
