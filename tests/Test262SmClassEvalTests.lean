import Test262SmClassEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassEval.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : focus 1 (.arrow (.term .read)) = none := by kernel_rfl
example : focus 2 (.arrow (.term .read)) = some Leaf.read := by kernel_rfl
example : inspect "new class extends class{} {constructor(){assert.sameValue(eval(\"super(); this;\"),this);assert.sameValue((()=>this)(),this);}}();new class extends class{} {constructor(){(()=>eval('super();'))();assert.sameValue(eval(\"(()=>this)()\"),this);}}();new class extends class{} {constructor(){eval(\"eval('super();')\");assert.sameValue(this,this);}}();" = some true := by kernel_rfl
example : inspect "class Guard extends class {} {constructor(){eval('typeof this')}}assert.throws(ReferenceError,()=>new Guard());assert.throws(ReferenceError,()=>{new class extends class {} {constructor(){eval('this;')}}});class Nested extends class {} {constructor(){eval(\"eval('this')\")}}assert.throws(ReferenceError,()=>new Nested());" = some true := by kernel_rfl
example : inspect "class NoBinding extends class {} {constructor(){(()=>eval('this'))()}}assert.throws(ReferenceError,()=>new NoBinding());" = some true := by kernel_rfl
example : inspect "class Guard extends class {} {constructor(){eval('typeof this')}}assert.throws(ReferenceError,()=>new Guard());class Guard extends class {} {constructor(){eval('typeof this')}}assert.throws(ReferenceError,()=>new Guard());" = none := by kernel_rfl
example : inspect "class Guard extends class {} {constructor(){eval('typeof this')}}assert.throws(ReferenceError,()=>new Other());" = none := by kernel_rfl
example : inspect "class ReferenceError extends class {} {constructor(){eval('typeof this')}}assert.throws(ReferenceError,()=>new ReferenceError());" = none := by kernel_rfl
example : inspect "new class extends class{} {constructor(){(()\n=>eval('super();'))();assert.sameValue(eval(\"(()=>this)()\"),this);}}();" = none := by kernel_rfl
example : inspect "new class extends class{} {constructor(){eval(\"eval('super(); hidden')\");assert.sameValue(this,this);}}();" = some false := by kernel_rfl
example : inspect "new class extends class{} {constructor(){super();super();}}();" = some false := by kernel_rfl
example : inspect "new class extends class{} {constructor(){this;super();}}();" = some false := by kernel_rfl
example : inspect "new class extends class{} {constructor(){eval('this')}}();" = some false := by kernel_rfl
example : inspect "new class extends class{} {constructor(){super();assert.sameValue(this,eval('typeof this'));}}();" = some false := by kernel_rfl
example : inspect "assert.throws(ReferenceError,()=>{new class extends class {} {constructor(){eval('super();')}}});" = some false := by kernel_rfl
example : inspect "new class extends class{} {constructor(){assert.sameValue((0,eval)(\"super(); this;\"),this);assert.sameValue((()=>this)(),this);}}();" = none := by kernel_rfl
example : inspect "new class extends class{} {constructor(){assert.sameValue(eval(\"super(); this;\"),this);assert.sameValue((()=>this)(),this);}}();more()" = none := by kernel_rfl
example : inspect "" = some false := by kernel_rfl

end JsProof.Test262.SmClassEval.Tests

#print axioms JsProof.Test262.SmClassEval.lex
#print axioms JsProof.Test262.SmClassEval.scheme
#print axioms JsProof.Test262.SmClassEval.piece
#print axioms JsProof.Test262.SmClassEval.Leaf
#print axioms JsProof.Test262.SmClassEval.Expr
#print axioms JsProof.Test262.SmClassEval.expression
#print axioms JsProof.Test262.SmClassEval.scriptBody
#print axioms JsProof.Test262.SmClassEval.decode
#print axioms JsProof.Test262.SmClassEval.Parsed
#print axioms JsProof.Test262.SmClassEval.decode_iff
#print axioms JsProof.Test262.SmClassEval.Command
#print axioms JsProof.Test262.SmClassEval.Entry
#print axioms JsProof.Test262.SmClassEval.Program
#print axioms JsProof.Test262.SmClassEval.command
#print axioms JsProof.Test262.SmClassEval.commands
#print axioms JsProof.Test262.SmClassEval.header
#print axioms JsProof.Test262.SmClassEval.negative
#print axioms JsProof.Test262.SmClassEval.only
#print axioms JsProof.Test262.SmClassEval.named
#print axioms JsProof.Test262.SmClassEval.entry
#print axioms JsProof.Test262.SmClassEval.entries
#print axioms JsProof.Test262.SmClassEval.parse
#print axioms JsProof.Test262.SmClassEval.Activation
#print axioms JsProof.Test262.SmClassEval.ResultOf
#print axioms JsProof.Test262.SmClassEval.emptyBase
#print axioms JsProof.Test262.SmClassEval.derived
#print axioms JsProof.Test262.SmClassEval.create
#print axioms JsProof.Test262.SmClassEval.rejectThis
#print axioms JsProof.Test262.SmClassEval.self
#print axioms JsProof.Test262.SmClassEval.before
#print axioms JsProof.Test262.SmClassEval.after
#print axioms JsProof.Test262.SmClassEval.instanceObj
#print axioms JsProof.Test262.SmClassEval.base
#print axioms JsProof.Test262.SmClassEval.bound
#print axioms JsProof.Test262.SmClassEval.bindNow
#print axioms JsProof.Test262.SmClassEval.constructed
#print axioms JsProof.Test262.SmClassEval.initialize_once
#print axioms JsProof.Test262.SmClassEval.initialize_twice
#print axioms JsProof.Test262.SmClassEval.execute
#print axioms JsProof.Test262.SmClassEval.super_then_read
#print axioms JsProof.Test262.SmClassEval.repeat_read
#print axioms JsProof.Test262.SmClassEval.transfer
#print axioms JsProof.Test262.SmClassEval.Path
#print axioms JsProof.Test262.SmClassEval.focus
#print axioms JsProof.Test262.SmClassEval.focus_iff
#print axioms JsProof.Test262.SmClassEval.Layer
#print axioms JsProof.Test262.SmClassEval.thisEnvironment
#print axioms JsProof.Test262.SmClassEval.Route
#print axioms JsProof.Test262.SmClassEval.Path.route
#print axioms JsProof.Test262.SmClassEval.Evaluate
#print axioms JsProof.Test262.SmClassEval.engine
#print axioms JsProof.Test262.SmClassEval.evaluate
#print axioms JsProof.Test262.SmClassEval.Direct
#print axioms JsProof.Test262.SmClassEval.performs
#print axioms JsProof.Test262.SmClassEval.Path.equivalent
#print axioms JsProof.Test262.SmClassEval.Path.direct_call
#print axioms JsProof.Test262.SmClassEval.disallowed
#print axioms JsProof.Test262.SmClassEval.applyExpr
#print axioms JsProof.Test262.SmClassEval.Stable
#print axioms JsProof.Test262.SmClassEval.stable
#print axioms JsProof.Test262.SmClassEval.Yielded
#print axioms JsProof.Test262.SmClassEval.apply_iff
#print axioms JsProof.Test262.SmClassEval.statement
#print axioms JsProof.Test262.SmClassEval.Did
#print axioms JsProof.Test262.SmClassEval.statement_iff
#print axioms JsProof.Test262.SmClassEval.run
#print axioms JsProof.Test262.SmClassEval.Commands
#print axioms JsProof.Test262.SmClassEval.run_iff
#print axioms JsProof.Test262.SmClassEval.Commands.preserved
#print axioms JsProof.Test262.SmClassEval.Linked
#print axioms JsProof.Test262.SmClassEval.links
#print axioms JsProof.Test262.SmClassEval.created
#print axioms JsProof.Test262.SmClassEval.Stable.bound
#print axioms JsProof.Test262.SmClassEval.Stable.fresh
#print axioms JsProof.Test262.SmClassEval.Did.stable
#print axioms JsProof.Test262.SmClassEval.Commands.keeps
#print axioms JsProof.Test262.SmClassEval.Commands.fresh
#print axioms JsProof.Test262.SmClassEval.Global
#print axioms JsProof.Test262.SmClassEval.start
#print axioms JsProof.Test262.SmClassEval.lookup
#print axioms JsProof.Test262.SmClassEval.caught
#print axioms JsProof.Test262.SmClassEval.conclude
#print axioms JsProof.Test262.SmClassEval.step
#print axioms JsProof.Test262.SmClassEval.Raised
#print axioms JsProof.Test262.SmClassEval.raised
#print axioms JsProof.Test262.SmClassEval.Step
#print axioms JsProof.Test262.SmClassEval.step_iff
#print axioms JsProof.Test262.SmClassEval.Step.ready
#print axioms JsProof.Test262.SmClassEval.Step.result
#print axioms JsProof.Test262.SmClassEval.Step.caught
#print axioms JsProof.Test262.SmClassEval.scriptRun
#print axioms JsProof.Test262.SmClassEval.Steps
#print axioms JsProof.Test262.SmClassEval.scriptRun_iff
#print axioms JsProof.Test262.SmClassEval.errors
#print axioms JsProof.Test262.SmClassEval.Steps.count
#print axioms JsProof.Test262.SmClassEval.approved
#print axioms JsProof.Test262.SmClassEval.Runs
#print axioms JsProof.Test262.SmClassEval.approved_iff
#print axioms JsProof.Test262.SmClassEval.Pass
#print axioms JsProof.Test262.SmClassEval.verified
#print axioms JsProof.Test262.SmClassEval.Pass.replay
