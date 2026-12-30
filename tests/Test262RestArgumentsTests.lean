import Test262RestArguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.RestArguments.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : Rest 7 [GeneratorMeta.num 9] [] := rest_iff.mpr rfl
example : ¬ Rest 0 [.undef] [] := fun h => nomatch rest_iff.mp h
example : (Input.apply [none]).Provided [.undef] (Input.apply [none]).store := provided rfl
example : (Input.apply []).Provided [] (Input.apply []).store := provided rfl
example : receive true (Objects.Value.primitive .null) = .primitive .null := by rfl
example : receive false (Objects.Value.primitive .null) = .object global := by rfl

example : inspect "assert.sameValue(\n (function(...args){return args.length;})(20,13,14,16,18),\n 5,\n \"Prefix  consumes part of the vector. All other indices become own array cells from the first index in order.\"\n);\nassert.sameValue(\n (function(a,...args){return args.length;})(20,13,14,16,18),\n 4,\n \"Prefix a, consumes part of the vector. All other indices become own array cells from the first index in order.\"\n);\nassert.sameValue(\n (function(a,b,...args){return args.length;})(20,13,14,16,18),\n 3,\n \"Prefix a,b, consumes part of the vector. All other indices become own array cells from the first index in order.\"\n);\nassert.sameValue(\n (function(a,b,c,...args){return args.length;})(20,13,14,16,18),\n 2,\n \"Prefix a,b,c, consumes part of the vector. All other indices become own array cells from the first index in order.\"\n);\nassert.sameValue(\n (function(a,b,c,d,...args){return args.length;})(20,13,14,16,18),\n 1,\n \"Prefix a,b,c,d, consumes part of the vector. All other indices become own array cells from the first index in order.\"\n);\nassert.sameValue(\n (function(a,b,c,d,e,...args){return args.length;})(20,13,14,16,18),\n 0,\n \"Prefix a,b,c,d,e, consumes part of the vector. All other indices become own array cells from the first index in order.\"\n);\n" = some true := by kernel_rfl
example : inspect "function af(...a){return a.length;}assert.sameValue(af.apply(null,[,7,,]),3,\"captured count\");assert.sameValue(af.call(null,4),1,\"captured count\");assert.sameValue(af.apply(null,[]),0,\"captured count\");assert.sameValue(af.apply(null,[6,,5]),3,\"captured count\");" = some true := by kernel_rfl
example : inspect "function af(...a){assert.sameValue(a.constructor,Array,\"ctor\");assert(Array.isArray(a),\"array\");}af(100,1);" = some true := by kernel_rfl
example : inspect "assert.sameValue(\n (function(a,b,c,...args){return args.length;})(10),\n 0,\n \"Prefix a,b,c, consumes part of the vector. All other indices become own array cells from the first index in order.\"\n);\n" = some true := by kernel_rfl
example : inspect "function af(...a){return a.length;}assert.sameValue(af.call(null),0,\"captured count\");" = some true := by kernel_rfl
example : inspect "function af(...a){return a.length;}assert.sameValue(af.apply(null,[,]),0,\"captured count\");" = some false := by kernel_rfl
example : inspect "function af(...a){return a.length;}assert.sameValue(af.apply(null,[,]),1,\"captured count\");" = some true := by kernel_rfl
example : inspect "function af(...a){return a.length;}assert.sameValue(af.call(null,2,3),1,\"captured count\");" = some false := by kernel_rfl
example : inspect "assert.sameValue(\n (function(a,b,...args){return args.length;})(20,13,14,16,18),\n 2,\n \"Prefix a,b, consumes part of the vector. All other indices become own array cells from the first index in order.\"\n);\n" = some false := by kernel_rfl
example : inspect "function af(...a){return a.length;}" = none := by kernel_rfl
example : inspect "function af(...a){assert.sameValue(a.constructor,Array,\"ctor\");assert(Array.isObject(a),\"array\");}af(100,1);" = none := by kernel_rfl
example : inspect "function af(...a){assert.sameValue(a.prototype,Array,\"ctor\");assert(Array.isArray(a),\"array\");}af(100,1);" = none := by kernel_rfl
example : inspect "assert.sameValue(\n (function(a,a,...args){return args.length;})(20,13,14,16,18),\n 3,\n \"Prefix a,a, consumes part of the vector. All other indices become own array cells from the first index in order.\"\n);\n" = none := by kernel_rfl
example : inspect "assert.sameValue(\n (function(a,b,...args,){return args.length;})(20,13,14,16,18),\n 3,\n \"Prefix a,b, consumes part of the vector. All other indices become own array cells from the first index in order.\"\n);\n" = none := by kernel_rfl
example : inspect "function af(...a){return/*\n*/a.length;}assert.sameValue(af.apply(null,[,7,,]),3,\"captured count\");assert.sameValue(af.call(null,4),1,\"captured count\");assert.sameValue(af.apply(null,[]),0,\"captured count\");assert.sameValue(af.apply(null,[6,,5]),3,\"captured count\");" = none := by kernel_rfl
example : inspect "function af(...a){return a.length;}assert.sameValue(af.apply(null,[,7,,]),3,\"captured count\");assert.sameValue(af.call(null,,4),1,\"captured count\");assert.sameValue(af.apply(null,[]),0,\"captured count\");assert.sameValue(af.apply(null,[6,,5]),3,\"captured count\");" = none := by kernel_rfl
example : inspect "function af(...a){return a.length;}assert.sameValue(af.apply(null,[1 2]),2,\"captured count\");" = none := by kernel_rfl
example : inspect "function af(...a){return b.length;}assert.sameValue(af.apply(null,[,7,,]),3,\"captured count\");assert.sameValue(af.call(null,4),1,\"captured count\");assert.sameValue(af.apply(null,[]),0,\"captured count\");assert.sameValue(af.apply(null,[6,,5]),3,\"captured count\");" = none := by kernel_rfl
example : inspect "function af(...a){assert.sameValue(a.constructor,Array,\"ctor\");assert(Array.isArray(a),\"array\");}af(100,1);throw 1;" = none := by kernel_rfl

end JsProof.Test262.RestArguments.Tests

#print axioms JsProof.Test262.RestArguments.Drain
#print axioms JsProof.Test262.RestArguments.Rest
#print axioms JsProof.Test262.RestArguments.drain_iff
#print axioms JsProof.Test262.RestArguments.rest_iff
#print axioms JsProof.Test262.RestArguments.cell
#print axioms JsProof.Test262.RestArguments.offset
#print axioms JsProof.Test262.RestArguments.dense
#print axioms JsProof.Test262.RestArguments.object
#print axioms JsProof.Test262.RestArguments.packed
#print axioms JsProof.Test262.RestArguments.Packed
#print axioms JsProof.Test262.RestArguments.allocate
#print axioms JsProof.Test262.RestArguments.Captured
#print axioms JsProof.Test262.RestArguments.capture
#print axioms JsProof.Test262.RestArguments.distinct
#print axioms JsProof.Test262.RestArguments.deny
#print axioms JsProof.Test262.RestArguments.ops
#print axioms JsProof.Test262.RestArguments.reader
#print axioms JsProof.Test262.RestArguments.prototype
#print axioms JsProof.Test262.RestArguments.ctor
#print axioms JsProof.Test262.RestArguments.global
#print axioms JsProof.Test262.RestArguments.target
#print axioms JsProof.Test262.RestArguments.fn
#print axioms JsProof.Test262.RestArguments.root
#print axioms JsProof.Test262.RestArguments.initial
#print axioms JsProof.Test262.RestArguments.declared
#print axioms JsProof.Test262.RestArguments.bound
#print axioms JsProof.Test262.RestArguments.Declared
#print axioms JsProof.Test262.RestArguments.named
#print axioms JsProof.Test262.RestArguments.Input
#print axioms JsProof.Test262.RestArguments.Input.lead
#print axioms JsProof.Test262.RestArguments.Input.store
#print axioms JsProof.Test262.RestArguments.Input.self
#print axioms JsProof.Test262.RestArguments.Input.request
#print axioms JsProof.Test262.RestArguments.Input.collect
#print axioms JsProof.Test262.RestArguments.Input.Provided
#print axioms JsProof.Test262.RestArguments.provided
#print axioms JsProof.Test262.RestArguments.receive
#print axioms JsProof.Test262.RestArguments.frame
#print axioms JsProof.Test262.RestArguments.invoke
#print axioms JsProof.Test262.RestArguments.enabled
#print axioms JsProof.Test262.RestArguments.Entered
#print axioms JsProof.Test262.RestArguments.entered
#print axioms JsProof.Test262.RestArguments.elision
#print axioms JsProof.Test262.RestArguments.Expect
#print axioms JsProof.Test262.RestArguments.Expect.prop
#print axioms JsProof.Test262.RestArguments.Expect.value
#print axioms JsProof.Test262.RestArguments.Probe
#print axioms JsProof.Test262.RestArguments.inspectArray
#print axioms JsProof.Test262.RestArguments.Read
#print axioms JsProof.Test262.RestArguments.observed
#print axioms JsProof.Test262.RestArguments.Probe.check
#print axioms JsProof.Test262.RestArguments.Probe.Ran
#print axioms JsProof.Test262.RestArguments.probe
#print axioms JsProof.Test262.RestArguments.Program
#print axioms JsProof.Test262.RestArguments.approved
#print axioms JsProof.Test262.RestArguments.Observed
#print axioms JsProof.Test262.RestArguments.evaluated
#print axioms JsProof.Test262.RestArguments.lex
#print axioms JsProof.Test262.RestArguments.number
#print axioms JsProof.Test262.RestArguments.numbers
#print axioms JsProof.Test262.RestArguments.literal
#print axioms JsProof.Test262.RestArguments.prefixNames
#print axioms JsProof.Test262.RestArguments.lead
#print axioms JsProof.Test262.RestArguments.lengthBody
#print axioms JsProof.Test262.RestArguments.same
#print axioms JsProof.Test262.RestArguments.message
#print axioms JsProof.Test262.RestArguments.expectation
#print axioms JsProof.Test262.RestArguments.index
#print axioms JsProof.Test262.RestArguments.invokeInput
#print axioms JsProof.Test262.RestArguments.sequence
#print axioms JsProof.Test262.RestArguments.shape
#print axioms JsProof.Test262.RestArguments.parse
#print axioms JsProof.Test262.RestArguments.Pass
#print axioms JsProof.Test262.RestArguments.verified
#print axioms JsProof.Test262.RestArguments.Pass.replay
