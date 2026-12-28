import Test262ArrowBindings
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ArrowBindings.Tests

def accepts (mode : Mode) (src : String) : Bool :=
  match lex src with
  | .ok ts => match read mode ts with
    | some p => check p
    | none => false
  | .error _ => false

def rest :=
  "var af=(a,...b)=>\n{ return [a,b.length] };assert.sameValue(af(7,3)[1],1);"

def wrongArrow :=
  "var af=(x)/*\n*/=>x;assert.sameValue(af(1),1);"

theorem rest_length : accepts .both rest = true := by kernel_rfl
theorem newline_rejected : accepts .both wrongArrow = false := by kernel_rfl

def createYield := "var af=yield=>1;"
def callYield := "var af=(yield)=>1;assert.sameValue(af(8),1);"

theorem creation_checked : accepts .sloppy createYield = true := by kernel_rfl
theorem no_strict_yield : accepts .both createYield = false := by kernel_rfl
theorem call_checked : accepts .sloppy callYield = true := by kernel_rfl

theorem object_default :
    accepts .both "var af=({x=9})=>x;assert.sameValue(af({}),9);assert.sameValue(af({x:0}),0);" =
      true := by kernel_rfl
theorem explicit_undefined :
    accepts .both "var af=(x=4)=>x;assert.sameValue(af(undefined),4);" = true := by kernel_rfl
theorem scalar_default :
    accepts .both "var af=(x=4)=>x;assert.sameValue(af(0),4);" = false := by kernel_rfl
theorem fallthrough :
    accepts .both "var af=x=>{x*x;};assert.sameValue(af(5),25);" = false := by kernel_rfl
theorem arithmetic :
    accepts .both "assert.sameValue(((x,y)=>x*y)(2,4),8);" = true := by kernel_rfl
theorem second_failure :
    accepts .both "var af=x=>x;assert.sameValue(af(1),1);assert.sameValue(af(2),1);" =
      false := by kernel_rfl
theorem final_assertion :
    accepts .both "assert.sameValue((x=>x)(3),3);assert(false);" = false := by kernel_rfl
theorem restricted_arguments :
    accepts .both "var af=arguments=>arguments;assert.sameValue(af(2),2);" = false := by kernel_rfl
theorem restricted_eval :
    accepts .sloppy "var af=eval=>eval;assert.sameValue(af(4),4);" = true := by kernel_rfl
theorem hidden_return :
    accepts .both "var af=x=>{return/*\n*/x;};assert.sameValue(af(4),4);" = false := by kernel_rfl
theorem duplicate :
    accepts .both "var af=(x,x)=>x;assert.sameValue(af(1,2),1);" = false := by kernel_rfl
theorem unbound :
    accepts .both "var af=x=>y;assert.sameValue(af(4),4);" = false := by kernel_rfl
theorem shadow :
    accepts .both "var assert=x=>x;assert.sameValue(assert(1),1);" = false := by kernel_rfl
theorem rest_ellipsis :
    accepts .both "var af=(. . .x)=>x.length;assert.sameValue(af(),0);" = false := by kernel_rfl
theorem unexpected_empty : accepts .both "var af=x=>x;" = false := by kernel_rfl
theorem no_calls : accepts .both "" = false := by kernel_rfl
theorem wrong_receiver :
    accepts .both "var af=x=>x;assert.sameValue(square(3),3);" = false := by kernel_rfl


end JsProof.Test262.ArrowBindings.Tests

#print axioms JsProof.Test262.ArrowBindings.Store
#print axioms JsProof.Test262.ArrowBindings.Mode
#print axioms JsProof.Test262.ArrowBindings.arrayProto
#print axioms JsProof.Test262.ArrowBindings.initial
#print axioms JsProof.Test262.ArrowBindings.array
#print axioms JsProof.Test262.ArrowBindings.ArrayResult
#print axioms JsProof.Test262.ArrowBindings.array_iff
#print axioms JsProof.Test262.ArrowBindings.array_shape
#print axioms JsProof.Test262.ArrowBindings.property
#print axioms JsProof.Test262.ArrowBindings.property_iff
#print axioms JsProof.Test262.ArrowBindings.property_observed
#print axioms JsProof.Test262.ArrowBindings.record
#print axioms JsProof.Test262.ArrowBindings.record_cell
#print axioms JsProof.Test262.ArrowBindings.Params
#print axioms JsProof.Test262.ArrowBindings.Params.arity
#print axioms JsProof.Test262.ArrowBindings.arity_default
#print axioms JsProof.Test262.ArrowBindings.Scope
#print axioms JsProof.Test262.ArrowBindings.Scope.lookup
#print axioms JsProof.Test262.ArrowBindings.arguments_outer
#print axioms JsProof.Test262.ArrowBindings.simple_agrees
#print axioms JsProof.Test262.ArrowBindings.first_binding
#print axioms JsProof.Test262.ArrowBindings.no_actual
#print axioms JsProof.Test262.ArrowBindings.initializeDefault
#print axioms JsProof.Test262.ArrowBindings.fallback_defined
#print axioms JsProof.Test262.ArrowBindings.leading
#print axioms JsProof.Test262.ArrowBindings.suffix
#print axioms JsProof.Test262.ArrowBindings.withRest
#print axioms JsProof.Test262.ArrowBindings.Params.bind
#print axioms JsProof.Test262.ArrowBindings.omitted
#print axioms JsProof.Test262.ArrowBindings.supplied
#print axioms JsProof.Test262.ArrowBindings.field_iff
#print axioms JsProof.Test262.ArrowBindings.rest_iff
#print axioms JsProof.Test262.ArrowBindings.rest_shape
#print axioms JsProof.Test262.ArrowBindings.Atom
#print axioms JsProof.Test262.ArrowBindings.Term
#print axioms JsProof.Test262.ArrowBindings.Body
#print axioms JsProof.Test262.ArrowBindings.Atom.eval
#print axioms JsProof.Test262.ArrowBindings.arithmetic
#print axioms JsProof.Test262.ArrowBindings.Term.eval
#print axioms JsProof.Test262.ArrowBindings.Evaluates
#print axioms JsProof.Test262.ArrowBindings.eval_iff
#print axioms JsProof.Test262.ArrowBindings.Body.run
#print axioms JsProof.Test262.ArrowBindings.concise_return
#print axioms JsProof.Test262.ArrowBindings.discard_iff
#print axioms JsProof.Test262.ArrowBindings.discard_effects
#print axioms JsProof.Test262.ArrowBindings.Definition
#print axioms JsProof.Test262.ArrowBindings.Closure
#print axioms JsProof.Test262.ArrowBindings.Definition.node
#print axioms JsProof.Test262.ArrowBindings.create
#print axioms JsProof.Test262.ArrowBindings.metadata
#print axioms JsProof.Test262.ArrowBindings.allocated
#print axioms JsProof.Test262.ArrowBindings.Installed
#print axioms JsProof.Test262.ArrowBindings.install
#print axioms JsProof.Test262.ArrowBindings.declared
#print axioms JsProof.Test262.ArrowBindings.installed
#print axioms JsProof.Test262.ArrowBindings.published
#print axioms JsProof.Test262.ArrowBindings.Closure.invoke
#print axioms JsProof.Test262.ArrowBindings.lexical
#print axioms JsProof.Test262.ArrowBindings.Completes
#print axioms JsProof.Test262.ArrowBindings.completes_iff
#print axioms JsProof.Test262.ArrowBindings.Called
#print axioms JsProof.Test262.ArrowBindings.called_iff
#print axioms JsProof.Test262.ArrowBindings.Called.unique
#print axioms JsProof.Test262.ArrowBindings.Argument
#print axioms JsProof.Test262.ArrowBindings.Argument.eval
#print axioms JsProof.Test262.ArrowBindings.arguments
#print axioms JsProof.Test262.ArrowBindings.argument_order
#print axioms JsProof.Test262.ArrowBindings.Projection
#print axioms JsProof.Test262.ArrowBindings.Projection.read
#print axioms JsProof.Test262.ArrowBindings.Call
#print axioms JsProof.Test262.ArrowBindings.Query
#print axioms JsProof.Test262.ArrowBindings.Closure.typeOf
#print axioms JsProof.Test262.ArrowBindings.observe
#print axioms JsProof.Test262.ArrowBindings.Observed
#print axioms JsProof.Test262.ArrowBindings.observed_iff
#print axioms JsProof.Test262.ArrowBindings.Probe
#print axioms JsProof.Test262.ArrowBindings.runProbe
#print axioms JsProof.Test262.ArrowBindings.probe_iff
#print axioms JsProof.Test262.ArrowBindings.series
#print axioms JsProof.Test262.ArrowBindings.Series
#print axioms JsProof.Test262.ArrowBindings.series_iff
#print axioms JsProof.Test262.ArrowBindings.Series.coverage
#print axioms JsProof.Test262.ArrowBindings.Immediate
#print axioms JsProof.Test262.ArrowBindings.Program
#print axioms JsProof.Test262.ArrowBindings.restricted
#print axioms JsProof.Test262.ArrowBindings.Params.restricted
#print axioms JsProof.Test262.ArrowBindings.Program.mode
#print axioms JsProof.Test262.ArrowBindings.Immediate.probe
#print axioms JsProof.Test262.ArrowBindings.sequence
#print axioms JsProof.Test262.ArrowBindings.Sequence
#print axioms JsProof.Test262.ArrowBindings.immediate_probe
#print axioms JsProof.Test262.ArrowBindings.sequence_iff
#print axioms JsProof.Test262.ArrowBindings.execute
#print axioms JsProof.Test262.ArrowBindings.Runs
#print axioms JsProof.Test262.ArrowBindings.execute_iff
#print axioms JsProof.Test262.ArrowBindings.check
#print axioms JsProof.Test262.ArrowBindings.check_iff
#print axioms JsProof.Test262.ArrowBindings.Runs.unique
#print axioms JsProof.Test262.ArrowBindings.Runs.declaration
#print axioms JsProof.Test262.ArrowBindings.Runs.zero_calls
#print axioms JsProof.Test262.ArrowBindings.Scanner.piece
#print axioms JsProof.Test262.ArrowBindings.Scanner.scan
#print axioms JsProof.Test262.ArrowBindings.Scanner.Scanned
#print axioms JsProof.Test262.ArrowBindings.Scanner.scan_sound
#print axioms JsProof.Test262.ArrowBindings.lex
#print axioms JsProof.Test262.ArrowBindings.scanned
#print axioms JsProof.Test262.ArrowBindings.supportedName
#print axioms JsProof.Test262.ArrowBindings.Params.valid
#print axioms JsProof.Test262.ArrowBindings.Params.bound
#print axioms JsProof.Test262.ArrowBindings.Read.params
#print axioms JsProof.Test262.ArrowBindings.Read.head
#print axioms JsProof.Test262.ArrowBindings.Read.head_iff
#print axioms JsProof.Test262.ArrowBindings.Read.atom
#print axioms JsProof.Test262.ArrowBindings.Read.term
#print axioms JsProof.Test262.ArrowBindings.Read.close
#print axioms JsProof.Test262.ArrowBindings.Read.body
#print axioms JsProof.Test262.ArrowBindings.Read.definition
#print axioms JsProof.Test262.ArrowBindings.Read.definition_iff
#print axioms JsProof.Test262.ArrowBindings.Read.argument
#print axioms JsProof.Test262.ArrowBindings.Read.args
#print axioms JsProof.Test262.ArrowBindings.Read.inputs
#print axioms JsProof.Test262.ArrowBindings.Read.call
#print axioms JsProof.Test262.ArrowBindings.Read.assertion
#print axioms JsProof.Test262.ArrowBindings.Read.expected
#print axioms JsProof.Test262.ArrowBindings.Read.query
#print axioms JsProof.Test262.ArrowBindings.Read.probe
#print axioms JsProof.Test262.ArrowBindings.Read.immediate
#print axioms JsProof.Test262.ArrowBindings.Read.many
#print axioms JsProof.Test262.ArrowBindings.Read.creationOnly
#print axioms JsProof.Test262.ArrowBindings.Read.varName
#print axioms JsProof.Test262.ArrowBindings.grammar
#print axioms JsProof.Test262.ArrowBindings.read
#print axioms JsProof.Test262.ArrowBindings.read_iff
#print axioms JsProof.Test262.ArrowBindings.Pass
#print axioms JsProof.Test262.ArrowBindings.pass
#print axioms JsProof.Test262.ArrowBindings.pass_both
#print axioms JsProof.Test262.ArrowBindings.replay
#print axioms JsProof.Test262.ArrowBindings.Pass.result
#print axioms JsProof.Test262.ArrowBindings.Pass.sloppy
#print axioms JsProof.Test262.ArrowBindings.Tests.rest_length
#print axioms JsProof.Test262.ArrowBindings.Tests.newline_rejected
#print axioms JsProof.Test262.ArrowBindings.Tests.creation_checked
#print axioms JsProof.Test262.ArrowBindings.Tests.no_strict_yield
#print axioms JsProof.Test262.ArrowBindings.Tests.call_checked
#print axioms JsProof.Test262.ArrowBindings.Tests.object_default
#print axioms JsProof.Test262.ArrowBindings.Tests.explicit_undefined
#print axioms JsProof.Test262.ArrowBindings.Tests.scalar_default
#print axioms JsProof.Test262.ArrowBindings.Tests.fallthrough
#print axioms JsProof.Test262.ArrowBindings.Tests.arithmetic
#print axioms JsProof.Test262.ArrowBindings.Tests.second_failure
#print axioms JsProof.Test262.ArrowBindings.Tests.final_assertion
#print axioms JsProof.Test262.ArrowBindings.Tests.restricted_arguments
#print axioms JsProof.Test262.ArrowBindings.Tests.restricted_eval
#print axioms JsProof.Test262.ArrowBindings.Tests.hidden_return
#print axioms JsProof.Test262.ArrowBindings.Tests.duplicate
#print axioms JsProof.Test262.ArrowBindings.Tests.unbound
#print axioms JsProof.Test262.ArrowBindings.Tests.shadow
#print axioms JsProof.Test262.ArrowBindings.Tests.rest_ellipsis
#print axioms JsProof.Test262.ArrowBindings.Tests.unexpected_empty
#print axioms JsProof.Test262.ArrowBindings.Tests.no_calls
#print axioms JsProof.Test262.ArrowBindings.Tests.wrong_receiver
