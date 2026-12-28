import Test262AsyncPrivateCall
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncPrivateCall.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


def client (f : Form) (outer : Values.Datum := .text [120]) : Program :=
  ⟨f,true,.text [120],.text [120],outer⟩

theorem field :
    test "var C=class{#m=async()=>12;method(){return this.#m();}}\nlet c=new C();c.method().then((value)=>assert.sameValue(value,12)).then($DONE,$DONE);" = true := by kernel_rfl

theorem bothGenerators : check (client .generator) = true := by kernel_rfl
theorem wrongExternalValue : check (client .method (.text [121])) = false := by kernel_rfl

theorem bothMethods : check (client .method) = true := by kernel_rfl
theorem asyncFunction :
    test "class C{#m=async function(){return 'x';};method(){return this.#m();}}let c=new C();c.method().then((value)=>assert.sameValue(value,'x')).then($DONE,$DONE);" = true := by kernel_rfl
theorem noAsi :
    test "var C=class{#m=async()=>12;method(){return this.#m();}}let c=new C();c.method().then((value)=>assert.sameValue(value,12)).then($DONE,$DONE);" = false := by kernel_rfl
theorem noArrow :
    test "var C=class{#m=async/*\n*/()=>12;method(){return this.#m();}}\nlet c=new C();c.method().then((value)=>assert.sameValue(value,12)).then($DONE,$DONE);" = false := by kernel_rfl
theorem missingReport :
    test "class C{#m=async()=>12;method(){return this.#m();}}let c=new C();c.method().then((value)=>assert.sameValue(value,12));" = false := by kernel_rfl
theorem wrongFieldResult :
    test "class C{#m=async()=>12;method(){return this.#m();}}let c=new C();c.method().then((value)=>assert.sameValue(value,13)).then($DONE,$DONE);" = false := by kernel_rfl
theorem missingNext :
    extract true ⟨{},[],false⟩ 7 (.fulfilled (.object 7)) = none := by kernel_rfl
theorem unfinished :
    extract true ⟨{},[(7,⟨.undef,false⟩)],false⟩ 7 (.fulfilled (.object 7)) = none := by kernel_rfl
theorem unresolved :
    finished ⟨({} : Ledger).alloc,[],true⟩ = false := by kernel_rfl
theorem promisedWrongKind :
    extract false ⟨{},[],false⟩ 7 (.fulfilled (.object 7)) = none := by kernel_rfl


end JsProof.Test262.AsyncPrivateCall.Tests

#print axioms JsProof.Test262.AsyncPrivateCall.Tokens
#print axioms JsProof.Test262.AsyncPrivateCall.Tag
#print axioms JsProof.Test262.AsyncPrivateCall.Input
#print axioms JsProof.Test262.AsyncPrivateCall.lineRest
#print axioms JsProof.Test262.AsyncPrivateCall.unit
#print axioms JsProof.Test262.AsyncPrivateCall.scan
#print axioms JsProof.Test262.AsyncPrivateCall.lex
#print axioms JsProof.Test262.AsyncPrivateCall.Form
#print axioms JsProof.Test262.AsyncPrivateCall.Form.methodBody
#print axioms JsProof.Test262.AsyncPrivateCall.Form.generatorBody
#print axioms JsProof.Test262.AsyncPrivateCall.Program
#print axioms JsProof.Test262.AsyncPrivateCall.Read.take
#print axioms JsProof.Test262.AsyncPrivateCall.Read.sameLine
#print axioms JsProof.Test262.AsyncPrivateCall.Read.literal
#print axioms JsProof.Test262.AsyncPrivateCall.Read.classHead
#print axioms JsProof.Test262.AsyncPrivateCall.Read.boundary
#print axioms JsProof.Test262.AsyncPrivateCall.Read.endClass
#print axioms JsProof.Test262.AsyncPrivateCall.Read.endChain
#print axioms JsProof.Test262.AsyncPrivateCall.Read.fieldValue
#print axioms JsProof.Test262.AsyncPrivateCall.Read.field
#print axioms JsProof.Test262.AsyncPrivateCall.Read.message
#print axioms JsProof.Test262.AsyncPrivateCall.Read.assertStart
#print axioms JsProof.Test262.AsyncPrivateCall.Read.text
#print axioms JsProof.Test262.AsyncPrivateCall.Read.helper
#print axioms JsProof.Test262.AsyncPrivateCall.Read.has
#print axioms JsProof.Test262.AsyncPrivateCall.Read.setup
#print axioms JsProof.Test262.AsyncPrivateCall.Read.functionName
#print axioms JsProof.Test262.AsyncPrivateCall.Read.callback
#print axioms JsProof.Test262.AsyncPrivateCall.Read.constructorBody
#print axioms JsProof.Test262.AsyncPrivateCall.Read.instances
#print axioms JsProof.Test262.AsyncPrivateCall.Read.external
#print axioms JsProof.Test262.AsyncPrivateCall.Read.method
#print axioms JsProof.Test262.AsyncPrivateCall.Read.script
#print axioms JsProof.Test262.AsyncPrivateCall.parse
#print axioms JsProof.Test262.AsyncPrivateCall.parse_iff
#print axioms JsProof.Test262.AsyncPrivateCall.units
#print axioms JsProof.Test262.AsyncPrivateCall.key
#print axioms JsProof.Test262.AsyncPrivateCall.World
#print axioms JsProof.Test262.AsyncPrivateCall.World.address
#print axioms JsProof.Test262.AsyncPrivateCall.privateGet
#print axioms JsProof.Test262.AsyncPrivateCall.missing
#print axioms JsProof.Test262.AsyncPrivateCall.private_no_parent
#print axioms JsProof.Test262.AsyncPrivateCall.attach
#print axioms JsProof.Test262.AsyncPrivateCall.attached
#print axioms JsProof.Test262.AsyncPrivateCall.allocateFunction
#print axioms JsProof.Test262.AsyncPrivateCall.function_name
#print axioms JsProof.Test262.AsyncPrivateCall.start
#print axioms JsProof.Test262.AsyncPrivateCall.create
#print axioms JsProof.Test262.AsyncPrivateCall.World.table
#print axioms JsProof.Test262.AsyncPrivateCall.inherited
#print axioms JsProof.Test262.AsyncPrivateCall.invisible
#print axioms JsProof.Test262.AsyncPrivateCall.named
#print axioms JsProof.Test262.AsyncPrivateCall.readPrivate
#print axioms JsProof.Test262.AsyncPrivateCall.readRef
#print axioms JsProof.Test262.AsyncPrivateCall.returnsThis
#print axioms JsProof.Test262.AsyncPrivateCall.constructorChecks
#print axioms JsProof.Test262.AsyncPrivateCall.outerChecks
#print axioms JsProof.Test262.AsyncPrivateCall.fieldCall
#print axioms JsProof.Test262.AsyncPrivateCall.guardTrue
#print axioms JsProof.Test262.AsyncPrivateCall.hidden
#print axioms JsProof.Test262.AsyncPrivateCall.internal
#print axioms JsProof.Test262.AsyncPrivateCall.external
#print axioms JsProof.Test262.AsyncPrivateCall.field_identity
#print axioms JsProof.Test262.AsyncPrivateCall.Role
#print axioms JsProof.Test262.AsyncPrivateCall.Task
#print axioms JsProof.Test262.AsyncPrivateCall.Ledger
#print axioms JsProof.Test262.AsyncPrivateCall.undef
#print axioms JsProof.Test262.AsyncPrivateCall.issue
#print axioms JsProof.Test262.AsyncPrivateCall.finish
#print axioms JsProof.Test262.AsyncPrivateCall.chain
#print axioms JsProof.Test262.AsyncPrivateCall.Context
#print axioms JsProof.Test262.AsyncPrivateCall.constructor
#print axioms JsProof.Test262.AsyncPrivateCall.enterPair
#print axioms JsProof.Test262.AsyncPrivateCall.enterField
#print axioms JsProof.Test262.AsyncPrivateCall.enter
#print axioms JsProof.Test262.AsyncPrivateCall.Issued
#print axioms JsProof.Test262.AsyncPrivateCall.entered
#print axioms JsProof.Test262.AsyncPrivateCall.Stage
#print axioms JsProof.Test262.AsyncPrivateCall.Task.stage
#print axioms JsProof.Test262.AsyncPrivateCall.sequence
#print axioms JsProof.Test262.AsyncPrivateCall.Iteration
#print axioms JsProof.Test262.AsyncPrivateCall.Queue
#print axioms JsProof.Test262.AsyncPrivateCall.extract
#print axioms JsProof.Test262.AsyncPrivateCall.Program.wants
#print axioms JsProof.Test262.AsyncPrivateCall.complete
#print axioms JsProof.Test262.AsyncPrivateCall.runOutside
#print axioms JsProof.Test262.AsyncPrivateCall.execute
#print axioms JsProof.Test262.AsyncPrivateCall.pop
#print axioms JsProof.Test262.AsyncPrivateCall.step
#print axioms JsProof.Test262.AsyncPrivateCall.step_iff
#print axioms JsProof.Test262.AsyncPrivateCall.launch
#print axioms JsProof.Test262.AsyncPrivateCall.constructor_issued
#print axioms JsProof.Test262.AsyncPrivateCall.initial
#print axioms JsProof.Test262.AsyncPrivateCall.pending
#print axioms JsProof.Test262.AsyncPrivateCall.retained
#print axioms JsProof.Test262.AsyncPrivateCall.drain
#print axioms JsProof.Test262.AsyncPrivateCall.Runs
#print axioms JsProof.Test262.AsyncPrivateCall.drain_iff
#print axioms JsProof.Test262.AsyncPrivateCall.Runs.deterministic
#print axioms JsProof.Test262.AsyncPrivateCall.resolved
#print axioms JsProof.Test262.AsyncPrivateCall.all_resolved
#print axioms JsProof.Test262.AsyncPrivateCall.finished
#print axioms JsProof.Test262.AsyncPrivateCall.quiescent
#print axioms JsProof.Test262.AsyncPrivateCall.reports_once
#print axioms JsProof.Test262.AsyncPrivateCall.compared
#print axioms JsProof.Test262.AsyncPrivateCall.generator_result
#print axioms JsProof.Test262.AsyncPrivateCall.no_second_report
#print axioms JsProof.Test262.AsyncPrivateCall.return_adopted
#print axioms JsProof.Test262.AsyncPrivateCall.check
#print axioms JsProof.Test262.AsyncPrivateCall.Effects
#print axioms JsProof.Test262.AsyncPrivateCall.check_iff
#print axioms JsProof.Test262.AsyncPrivateCall.Pass
#print axioms JsProof.Test262.AsyncPrivateCall.pass_both
#print axioms JsProof.Test262.AsyncPrivateCall.replay
#print axioms JsProof.Test262.AsyncPrivateCall.Pass.behavior
#print axioms JsProof.Test262.AsyncPrivateCall.Tests.field
#print axioms JsProof.Test262.AsyncPrivateCall.Tests.bothGenerators
#print axioms JsProof.Test262.AsyncPrivateCall.Tests.wrongExternalValue
#print axioms JsProof.Test262.AsyncPrivateCall.Tests.bothMethods
#print axioms JsProof.Test262.AsyncPrivateCall.Tests.asyncFunction
#print axioms JsProof.Test262.AsyncPrivateCall.Tests.noAsi
#print axioms JsProof.Test262.AsyncPrivateCall.Tests.noArrow
#print axioms JsProof.Test262.AsyncPrivateCall.Tests.missingReport
#print axioms JsProof.Test262.AsyncPrivateCall.Tests.wrongFieldResult
#print axioms JsProof.Test262.AsyncPrivateCall.Tests.missingNext
#print axioms JsProof.Test262.AsyncPrivateCall.Tests.unfinished
#print axioms JsProof.Test262.AsyncPrivateCall.Tests.unresolved
#print axioms JsProof.Test262.AsyncPrivateCall.Tests.promisedWrongKind
