import Test262EvalCells
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.EvalCells.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false

def removed (expr : String) :=
  "var initial,postDeletion;(function(){eval('initial=f;delete f;" ++
  "postDeletion=function(){" ++ expr ++ ";};function f(){return 88;}');}());" ++
  "assert.sameValue(typeof initial,'function');assert.sameValue(initial(),88);" ++
  "assert.throws(ReferenceError,postDeletion,'binding may be deleted');"

theorem escaped : accepts (removed "f") = true := by kernel_rfl

def changed (n : String) :=
  "var initial=null;var postAssignment;(function(){eval('initial=x; x=11;" ++
  "postAssignment=x;var x;');}());assert.sameValue(initial,undefined);" ++
  "assert.sameValue(postAssignment," ++ n ++ ",'binding is mutable');" ++
  "assert.throws(ReferenceError,function(){x;});"

theorem mutable : accepts (changed "11") = true := by kernel_rfl
theorem wrongName : accepts (removed "x") = false := by kernel_rfl

theorem wrongValue : accepts (changed "12") = false := by kernel_rfl

theorem trailing : accepts (changed "11" ++ "initial++;") = false := by kernel_rfl

theorem oldCell : accepts ("var initial; (function(){ var x=51; eval('initial=x;var x;');" ++
    "}());assert.sameValue(initial,51);assert.throws(ReferenceError,function(){x;});") =
    true := by kernel_rfl

theorem wrongCallback : accepts ("var initial;(function(){var x=51;eval('initial=x;var x;');" ++
    "}());assert.sameValue(initial,51);assert.throws(ReferenceError,function(){f;});") =
    false := by kernel_rfl

theorem illegalTail :
    inner (GeneratorMeta.ascii "initial=x;x=11;postAssignment=x;var x;x=12;") =
    none := by kernel_rfl

theorem noCallback :
    inner (GeneratorMeta.ascii "initial=x;delete x;var x;") = none := by kernel_rfl

theorem staleBindingOnly :
    fetch ⟨1,"x"⟩ (erase ⟨1,"x"⟩ [(⟨1,"x"⟩,⟨.undef,true⟩),(⟨1,"x"⟩,⟨.undef,true⟩)]) =
      none := by kernel_rfl

theorem outerSurvives :
    fetch ⟨0,"x"⟩ (erase ⟨1,"x"⟩ [(⟨1,"x"⟩,⟨.undef,true⟩),(⟨0,"x"⟩,⟨.undef,false⟩)]) =
      some ⟨.undef,false⟩ := by kernel_rfl


end JsProof.Test262.EvalCells.Tests

#print axioms JsProof.Test262.EvalCells.Location
#print axioms JsProof.Test262.EvalCells.Cell
#print axioms JsProof.Test262.EvalCells.Memory
#print axioms JsProof.Test262.EvalCells.fetch
#print axioms JsProof.Test262.EvalCells.erase
#print axioms JsProof.Test262.EvalCells.put
#print axioms JsProof.Test262.EvalCells.erased
#print axioms JsProof.Test262.EvalCells.unaffected
#print axioms JsProof.Test262.EvalCells.updated
#print axioms JsProof.Test262.EvalCells.frame
#print axioms JsProof.Test262.EvalCells.assign
#print axioms JsProof.Test262.EvalCells.remove
#print axioms JsProof.Test262.EvalCells.install
#print axioms JsProof.Test262.EvalCells.fresh
#print axioms JsProof.Test262.EvalCells.prior_var
#print axioms JsProof.Test262.EvalCells.prior_function
#print axioms JsProof.Test262.EvalCells.assignment
#print axioms JsProof.Test262.EvalCells.fixed
#print axioms JsProof.Test262.EvalCells.Scope
#print axioms JsProof.Test262.EvalCells.Heap
#print axioms JsProof.Test262.EvalCells.outer
#print axioms JsProof.Test262.EvalCells.localId
#print axioms JsProof.Test262.EvalCells.evalId
#print axioms JsProof.Test262.EvalCells.callId
#print axioms JsProof.Test262.EvalCells.root
#print axioms JsProof.Test262.EvalCells.localFrame
#print axioms JsProof.Test262.EvalCells.top
#print axioms JsProof.Test262.EvalCells.inside
#print axioms JsProof.Test262.EvalCells.nested
#print axioms JsProof.Test262.EvalCells.enter
#print axioms JsProof.Test262.EvalCells.ctor
#print axioms JsProof.Test262.EvalCells.proto
#print axioms JsProof.Test262.EvalCells.errorPrototype
#print axioms JsProof.Test262.EvalCells.errorObject
#print axioms JsProof.Test262.EvalCells.realm
#print axioms JsProof.Test262.EvalCells.Store
#print axioms JsProof.Test262.EvalCells.Store.heap
#print axioms JsProof.Test262.EvalCells.intrinsic
#print axioms JsProof.Test262.EvalCells.Store.reserve
#print axioms JsProof.Test262.EvalCells.Store.bind
#print axioms JsProof.Test262.EvalCells.Store.publish
#print axioms JsProof.Test262.EvalCells.Store.declare
#print axioms JsProof.Test262.EvalCells.reference
#print axioms JsProof.Test262.EvalCells.reference_fresh
#print axioms JsProof.Test262.EvalCells.context
#print axioms JsProof.Test262.EvalCells.sameHeap
#print axioms JsProof.Test262.EvalCells.same_iff
#print axioms JsProof.Test262.EvalCells.readValue
#print axioms JsProof.Test262.EvalCells.read_iff_value
#print axioms JsProof.Test262.EvalCells.absent
#print axioms JsProof.Test262.EvalCells.absent_iff
#print axioms JsProof.Test262.EvalCells.missing
#print axioms JsProof.Test262.EvalCells.Missing
#print axioms JsProof.Test262.EvalCells.missing_iff
#print axioms JsProof.Test262.EvalCells.FunctionBody
#print axioms JsProof.Test262.EvalCells.FunctionBody.arity
#print axioms JsProof.Test262.EvalCells.function
#print axioms JsProof.Test262.EvalCells.constant_callable
#print axioms JsProof.Test262.EvalCells.function_frame
#print axioms JsProof.Test262.EvalCells.code
#print axioms JsProof.Test262.EvalCells.gate
#print axioms JsProof.Test262.EvalCells.destination
#print axioms JsProof.Test262.EvalCells.strict_destination
#print axioms JsProof.Test262.EvalCells.sloppy_destination
#print axioms JsProof.Test262.EvalCells.initialBinding
#print axioms JsProof.Test262.EvalCells.instantiate
#print axioms JsProof.Test262.EvalCells.global_frame
#print axioms JsProof.Test262.EvalCells.direct_var
#print axioms JsProof.Test262.EvalCells.private_globals
#print axioms JsProof.Test262.EvalCells.owner
#print axioms JsProof.Test262.EvalCells.writeVar
#print axioms JsProof.Test262.EvalCells.private_assignment
#print axioms JsProof.Test262.EvalCells.Change
#print axioms JsProof.Test262.EvalCells.Decl
#print axioms JsProof.Test262.EvalCells.Decl.name
#print axioms JsProof.Test262.EvalCells.Decl.body
#print axioms JsProof.Test262.EvalCells.Body
#print axioms JsProof.Test262.EvalCells.Body.name
#print axioms JsProof.Test262.EvalCells.modification
#print axioms JsProof.Test262.EvalCells.inner
#print axioms JsProof.Test262.EvalCells.decode
#print axioms JsProof.Test262.EvalCells.recovered
#print axioms JsProof.Test262.EvalCells.Program
#print axioms JsProof.Test262.EvalCells.lex
#print axioms JsProof.Test262.EvalCells.Read.opening
#print axioms JsProof.Test262.EvalCells.Read.Slot
#print axioms JsProof.Test262.EvalCells.Read.setupPost
#print axioms JsProof.Test262.EvalCells.Read.setup
#print axioms JsProof.Test262.EvalCells.Read.prior
#print axioms JsProof.Test262.EvalCells.Read.admitted
#print axioms JsProof.Test262.EvalCells.Read.answer
#print axioms JsProof.Test262.EvalCells.Read.checkChange
#print axioms JsProof.Test262.EvalCells.Read.invocation
#print axioms JsProof.Test262.EvalCells.Read.script
#print axioms JsProof.Test262.EvalCells.parse
#print axioms JsProof.Test262.EvalCells.parse_iff
#print axioms JsProof.Test262.EvalCells.argument
#print axioms JsProof.Test262.EvalCells.reserveSecond
#print axioms JsProof.Test262.EvalCells.start
#print axioms JsProof.Test262.EvalCells.Closure
#print axioms JsProof.Test262.EvalCells.capture
#print axioms JsProof.Test262.EvalCells.active
#print axioms JsProof.Test262.EvalCells.ReturnState
#print axioms JsProof.Test262.EvalCells.Store.writeLocal
#print axioms JsProof.Test262.EvalCells.Store.deleteLocal
#print axioms JsProof.Test262.EvalCells.deleted
#print axioms JsProof.Test262.EvalCells.saveDeleted
#print axioms JsProof.Test262.EvalCells.saveAssigned
#print axioms JsProof.Test262.EvalCells.finish
#print axioms JsProof.Test262.EvalCells.delete_capture
#print axioms JsProof.Test262.EvalCells.frame_value
#print axioms JsProof.Test262.EvalCells.assigned_value
#print axioms JsProof.Test262.EvalCells.evaluate
#print axioms JsProof.Test262.EvalCells.engine
#print axioms JsProof.Test262.EvalCells.Trace
#print axioms JsProof.Test262.EvalCells.evaluate_iff
#print axioms JsProof.Test262.EvalCells.Trace.deletion
#print axioms JsProof.Test262.EvalCells.Trace.mutation
#print axioms JsProof.Test262.EvalCells.Trace.function_identity
#print axioms JsProof.Test262.EvalCells.Trace.variable_identity
#print axioms JsProof.Test262.EvalCells.assertion
#print axioms JsProof.Test262.EvalCells.assignmentCheck
#print axioms JsProof.Test262.EvalCells.callback
#print axioms JsProof.Test262.EvalCells.invoke
#print axioms JsProof.Test262.EvalCells.run
#print axioms JsProof.Test262.EvalCells.Evidence
#print axioms JsProof.Test262.EvalCells.Witness
#print axioms JsProof.Test262.EvalCells.run_iff
#print axioms JsProof.Test262.EvalCells.Evidence.escaped
#print axioms JsProof.Test262.EvalCells.Evidence.saved_function
#print axioms JsProof.Test262.EvalCells.check
#print axioms JsProof.Test262.EvalCells.check_iff
#print axioms JsProof.Test262.EvalCells.Pass
#print axioms JsProof.Test262.EvalCells.pass_sloppy
#print axioms JsProof.Test262.EvalCells.replay
#print axioms JsProof.Test262.EvalCells.no_strict
#print axioms JsProof.Test262.EvalCells.Pass.effects
#print axioms JsProof.Test262.EvalCells.Tests.escaped
#print axioms JsProof.Test262.EvalCells.Tests.mutable
#print axioms JsProof.Test262.EvalCells.Tests.wrongName
#print axioms JsProof.Test262.EvalCells.Tests.wrongValue
#print axioms JsProof.Test262.EvalCells.Tests.trailing
#print axioms JsProof.Test262.EvalCells.Tests.oldCell
#print axioms JsProof.Test262.EvalCells.Tests.wrongCallback
#print axioms JsProof.Test262.EvalCells.Tests.illegalTail
#print axioms JsProof.Test262.EvalCells.Tests.noCallback
#print axioms JsProof.Test262.EvalCells.Tests.staleBindingOnly
#print axioms JsProof.Test262.EvalCells.Tests.outerSurvives
