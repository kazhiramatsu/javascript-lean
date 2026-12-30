import Test262SmAsyncProperty
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmAsyncProperty.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "{let a={async(){}};assert.sameValue(a.async.name,\"async\");assert.sameValue(a.async instanceof Function,true);}\n{let {async:a=27}={async:0};assert.sameValue(a,0);}\n{let {async:a=27}={};assert.sameValue(a,27);}\n{let {async,other:other=1}={async:42,other:80};let a={other,async};assert.sameValue(a.async,42);assert.sameValue(a.other,80);}" = some true := by kernel_rfl
example : inspect "{let a={async(){}};assert.sameValue(a.async.name,\"async\");assert.sameValue(a.async instanceof Function,true);}\n{let {async:a=27}={async:0};assert.sameValue(a,27);}\n{let {async:a=27}={};assert.sameValue(a,27);}\n{let {async,other:other=1}={async:42,other:80};let a={other,async};assert.sameValue(a.async,42);assert.sameValue(a.other,80);}" = some false := by kernel_rfl
example : inspect "{let a={async(){}};assert.sameValue(a.async.name,\"other\");assert.sameValue(a.async instanceof Function,true);}\n{let {async:a=27}={async:0};assert.sameValue(a,0);}\n{let {async:a=27}={};assert.sameValue(a,27);}\n{let {async,other:other=1}={async:42,other:80};let a={other,async};assert.sameValue(a.async,42);assert.sameValue(a.other,80);}" = some false := by kernel_rfl
example : inspect "{let a={async(){}};assert.sameValue(a.async.name,\"async\");assert.sameValue(a.async instanceof Function,false);}\n{let {async:a=27}={async:0};assert.sameValue(a,0);}\n{let {async:a=27}={};assert.sameValue(a,27);}\n{let {async,other:other=1}={async:42,other:80};let a={other,async};assert.sameValue(a.async,42);assert.sameValue(a.other,80);}" = some false := by kernel_rfl
example : inspect "{let async=7;assert.sameValue(async,7);} {assert.sameValue(async,7);}" = some false := by kernel_rfl
example : inspect "{let a={async};assert.sameValue(a.async,2);}" = some false := by kernel_rfl
example : inspect "{let async=1;let async=2;assert.sameValue(async,2);}" = some false := by kernel_rfl
example : inspect "{let {async:a,other:a}={};assert.sameValue(a,1);}" = none := by kernel_rfl
example : inspect "{let a={async x(){}};assert.sameValue(a.x.name,'async');}" = none := by kernel_rfl
example : inspect "{let a={async(){return 1;}};assert.sameValue(a.async.name,'async');}" = none := by kernel_rfl
example : inspect "{let {async=1}={};}" = none := by kernel_rfl
example : inspect "{let a={async:1,async:2};assert.sameValue(a.async,1);}" = none := by kernel_rfl

end JsProof.Test262.SmAsyncProperty.Tests

#print axioms JsProof.Test262.SmAsyncProperty.Name
#print axioms JsProof.Test262.SmAsyncProperty.Name.id
#print axioms JsProof.Test262.SmAsyncProperty.initial
#print axioms JsProof.Test262.SmAsyncProperty.read
#print axioms JsProof.Test262.SmAsyncProperty.Reads
#print axioms JsProof.Test262.SmAsyncProperty.read_iff
#print axioms JsProof.Test262.SmAsyncProperty.Reads.gets
#print axioms JsProof.Test262.SmAsyncProperty.base
#print axioms JsProof.Test262.SmAsyncProperty.method
#print axioms JsProof.Test262.SmAsyncProperty.box
#print axioms JsProof.Test262.SmAsyncProperty.withMethod
#print axioms JsProof.Test262.SmAsyncProperty.bound
#print axioms JsProof.Test262.SmAsyncProperty.method_allocated
#print axioms JsProof.Test262.SmAsyncProperty.method_metadata
#print axioms JsProof.Test262.SmAsyncProperty.method_function
#print axioms JsProof.Test262.SmAsyncProperty.Field
#print axioms JsProof.Test262.SmAsyncProperty.Field.load
#print axioms JsProof.Test262.SmAsyncProperty.materialize
#print axioms JsProof.Test262.SmAsyncProperty.Made
#print axioms JsProof.Test262.SmAsyncProperty.made_iff
#print axioms JsProof.Test262.SmAsyncProperty.Literal
#print axioms JsProof.Test262.SmAsyncProperty.Literal.make
#print axioms JsProof.Test262.SmAsyncProperty.missing_default
#print axioms JsProof.Test262.SmAsyncProperty.Binding
#print axioms JsProof.Test262.SmAsyncProperty.Binding.select
#print axioms JsProof.Test262.SmAsyncProperty.uses_default
#print axioms JsProof.Test262.SmAsyncProperty.defined
#print axioms JsProof.Test262.SmAsyncProperty.unpackFields
#print axioms JsProof.Test262.SmAsyncProperty.Bound
#print axioms JsProof.Test262.SmAsyncProperty.unpack_iff
#print axioms JsProof.Test262.SmAsyncProperty.bound_value
#print axioms JsProof.Test262.SmAsyncProperty.Bound.same_heap
#print axioms JsProof.Test262.SmAsyncProperty.Term
#print axioms JsProof.Test262.SmAsyncProperty.getField
#print axioms JsProof.Test262.SmAsyncProperty.Term.eval
#print axioms JsProof.Test262.SmAsyncProperty.Access
#print axioms JsProof.Test262.SmAsyncProperty.access_iff
#print axioms JsProof.Test262.SmAsyncProperty.ValueOf
#print axioms JsProof.Test262.SmAsyncProperty.eval_iff
#print axioms JsProof.Test262.SmAsyncProperty.Expect
#print axioms JsProof.Test262.SmAsyncProperty.Expect.value
#print axioms JsProof.Test262.SmAsyncProperty.Cmd
#print axioms JsProof.Test262.SmAsyncProperty.Cmd.exec
#print axioms JsProof.Test262.SmAsyncProperty.Step
#print axioms JsProof.Test262.SmAsyncProperty.exec_iff
#print axioms JsProof.Test262.SmAsyncProperty.Block
#print axioms JsProof.Test262.SmAsyncProperty.Program
#print axioms JsProof.Test262.SmAsyncProperty.block
#print axioms JsProof.Test262.SmAsyncProperty.Steps
#print axioms JsProof.Test262.SmAsyncProperty.block_iff
#print axioms JsProof.Test262.SmAsyncProperty.leave
#print axioms JsProof.Test262.SmAsyncProperty.run
#print axioms JsProof.Test262.SmAsyncProperty.Blocks
#print axioms JsProof.Test262.SmAsyncProperty.blocks_iff
#print axioms JsProof.Test262.SmAsyncProperty.Blocks.closed
#print axioms JsProof.Test262.SmAsyncProperty.Steps.test
#print axioms JsProof.Test262.SmAsyncProperty.lex
#print axioms JsProof.Test262.SmAsyncProperty.ident
#print axioms JsProof.Test262.SmAsyncProperty.optional
#print axioms JsProof.Test262.SmAsyncProperty.entry
#print axioms JsProof.Test262.SmAsyncProperty.binding
#print axioms JsProof.Test262.SmAsyncProperty.entries
#print axioms JsProof.Test262.SmAsyncProperty.literal
#print axioms JsProof.Test262.SmAsyncProperty.declaration
#print axioms JsProof.Test262.SmAsyncProperty.term
#print axioms JsProof.Test262.SmAsyncProperty.expect
#print axioms JsProof.Test262.SmAsyncProperty.command
#print axioms JsProof.Test262.SmAsyncProperty.commands
#print axioms JsProof.Test262.SmAsyncProperty.parseBlocks
#print axioms JsProof.Test262.SmAsyncProperty.parse
#print axioms JsProof.Test262.SmAsyncProperty.approved
#print axioms JsProof.Test262.SmAsyncProperty.Runs
#print axioms JsProof.Test262.SmAsyncProperty.approved_iff
#print axioms JsProof.Test262.SmAsyncProperty.Blocks.member
#print axioms JsProof.Test262.SmAsyncProperty.Runs.verified
#print axioms JsProof.Test262.SmAsyncProperty.Pass
#print axioms JsProof.Test262.SmAsyncProperty.verified
#print axioms JsProof.Test262.SmAsyncProperty.Pass.replay
