import Test262Uint8Guard
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.Uint8Guard.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



def checked (profile : Profile) (body : String) : Bool :=
  match lex body with
  | .ok ts =>
    match parse ts with
    | some p => approved profile p
    | none => false
  | _ => false

def noNew := "assert(!isConstructor(Uint8Array.prototype.setFromHex),\"target.setFromHex is not a constructor\");assert.throws(TypeError,function(){var target=new Uint8Array(3);new target.setFromHex(\"\");});"
def noStatic := "assert(!isConstructor(Uint8Array.fromBase64),'Uint8Array.fromBase64 is not a constructor');assert.throws(TypeError,function(){new Uint8Array.fromBase64(\"\");});"
def noOutput := "assert(!isConstructor(Uint8Array.prototype.toHex),\"Uint8Array.prototype.toHex is not a constructor\");var uint8Array=new Uint8Array(3);assert.throws(TypeError,function(){new uint8Array.toHex();});"
def noCoerce := "var toStringCalls=0;var throwyToString={toString:function(){toStringCalls+=1;throw new Test262Error('toString called');}};assert.throws(TypeError,function(){var target=new Uint8Array(0);target.setFromHex(throwyToString);});assert.sameValue(toStringCalls,0);"
def detachedHex := "var target=new Uint8Array([1,2]);$DETACHBUFFER(target.buffer);assert.throws(TypeError,function(){target.setFromHex(\"ff\");});"
def detachedEmpty := "var array=new Uint8Array(0);$DETACHBUFFER(array.buffer);assert.throws(TypeError,function(){array.toHex();});"
def traps := "var toStringCalls=0;var throwyToString={toString:function(){toStringCalls+=1;throw new Test262Error('toString called');}};assert.throws(TypeError,function(){var target=new Uint8Array(0);target.setFromBase64(throwyToString);});assert.sameValue(toStringCalls,0);var optionAccesses=0;var touchyOptions={};Object.defineProperty(touchyOptions,'alphabet',{get:function(){optionAccesses+=1;throw new Test262Error(\"alphabet accessed\");}});Object.defineProperty(touchyOptions,'lastChunkHandling',{get:function(){optionAccesses+=1;throw new Test262Error(\"lastChunkHandling accessed\");}});assert.throws(TypeError,function(){var target=new Uint8Array(0);target.setFromBase64(throwyToString,touchyOptions);});assert.sameValue(toStringCalls,0);assert.sameValue(optionAccesses,0);"
def detachIn := "var target=new Uint8Array([1,2]);$DETACHBUFFER(target.buffer);assert.throws(TypeError,function(){target.setFromBase64(\"AA==\");});var getterCalls=0;var targetDetachingOptions={};Object.defineProperty(targetDetachingOptions,\"alphabet\",{get:function(){getterCalls+=1;$DETACHBUFFER(target.buffer);return \"base64\";}});var target=new Uint8Array([1,2]);assert.throws(TypeError,function(){target.setFromBase64(\"AA==\",targetDetachingOptions);});assert.sameValue(getterCalls,1);"
def detachOut := "var array=new Uint8Array(3);var getterCalls=0;var receiverDetachingOptions={};Object.defineProperty(receiverDetachingOptions,\"alphabet\",{get:function(){getterCalls+=1;$DETACHBUFFER(array.buffer);return \"base64\";}});assert.throws(TypeError,function(){array.toBase64(receiverDetachingOptions);});assert.sameValue(getterCalls,1);var detached=new Uint8Array(3);$DETACHBUFFER(detached.buffer);var getterCalls=0;var sideEffectingOptions={};Object.defineProperty(sideEffectingOptions,\"alphabet\",{get:function(){getterCalls+=1;return \"base64\";}});assert.throws(TypeError,function(){detached.toBase64(sideEffectingOptions);});assert.sameValue(getterCalls,1);"

theorem ctor : checked .constructor noNew = true := by kernel_rfl
theorem brand_before_storage : checked .detach detachedEmpty = true := by kernel_rfl
theorem input_gate : checked .string noCoerce = true := by kernel_rfl

example : prepare (realm 0 .detach) .toBase64 target .undef (.object 0) (fresh 0 .detach) =
    some (.typeError,closed 0 .detach [access,.detached]) := by kernel_rfl
example : prepare (realm 0 .observe) .toBase64 target .undef (.object 0)
    (closed 0 .observe [.detached]) =
    some (.typeError,closed 0 .observe [.detached,access]) := by kernel_rfl
example : prepare (realm 0 .poison) .setFromBase64 target badString (.object 0)
    (fresh 0 .poison) = some (.typeError,fresh 0 .poison) := by kernel_rfl
example : prepare (realm 0 .poison) .fromBase64 .undef (wordValue "Zg==") (.object 0)
    (fresh 0 .poison) =
    some (.throwValue bomb,{fresh 0 .poison with extra := State.mk (.array 0 none) [access]}) :=
  by kernel_rfl
example : prepare (realm 8 .poison) .toBase64 (.object 4) .undef (.object 0)
    (fresh 8 .poison) = some (.typeError,fresh 8 .poison) := by kernel_rfl
example : options .fromBase64 (call .poison) 0 (.object 0) (fresh 8 .poison) = none := by kernel_rfl
example : options .toBase64 (call .observe) 1 (.primitive .null) (fresh 0 .observe) =
    some (.typeError,fresh 0 .observe) := by kernel_rfl
example : alphabet (wordValue "Base64") = none := by kernel_rfl
example : handling (wordValue "loose") = some .loose := by kernel_rfl
example : handling (wordValue "strict") = some .strict := by kernel_rfl
example : handling (wordValue "stop-before-partial") = some .stop := by kernel_rfl
example : finish .toBase64 .url (.normal (.object 2)) = .normal ⟨.url,.loose,true⟩ :=
  by kernel_rfl
example : finish .fromBase64 .url (.normal (.object 2)) = .typeError := by kernel_rfl
example : approved .detach (.detached .fromHex [] []) = false := by kernel_rfl
example : approved .string (.rejectString .toHex 0) = false := by kernel_rfl
example : approved .string (.rejectString .setFromBase64 4097) = false := by kernel_rfl

#guard checked .constructor noOutput
#guard checked .constructor noStatic
#guard checked .detach detachedHex
#guard checked .string traps
#guard checked .detach detachIn
#guard checked .detach detachOut
#guard !checked .detach ""
#guard !checked .constructor detachedEmpty
#guard !checked .detach noCoerce
#guard !checked .string noOutput
#guard !checked .string (noCoerce.replace "throw new" "throw\nnew")
#guard !checked .string (noCoerce.replace "toStringCalls,0" "toStringCalls,1")
#guard !checked .string (traps.replace "touchyOptions" "unused")
#guard !checked .string (traps.replace "alphabet" "omitPadding")
#guard !checked .detach (detachIn.replace "[1,2]" "[0,256]")
#guard !checked .detach (detachIn.replace "return " "return/*\n*/")
#guard !checked .detach (detachIn.replace "getterCalls,1" "getterCalls,0")
#guard !checked .detach (detachOut.replace "detached.buffer" "array.buffer")
#guard !checked .detach (detachOut.replace "sideEffectingOptions" "receiverDetachingOptions")
#guard !checked .detach (detachedHex.replace "target.buffer" "target")
#guard !checked .constructor (noNew.replace "isConstructor" "isCallable")
#guard !checked .constructor (noNew.replace "new target" "target")
#guard !checked .constructor (noOutput.replace "new Uint8Array(3)" "new Int8Array(3)")
#guard !checked .constructor (noStatic ++ "x()")


end JsProof.Test262.Uint8Guard.Tests

#print axioms JsProof.Test262.Uint8Guard.Method
#print axioms JsProof.Test262.Uint8Guard.Method.factory
#print axioms JsProof.Test262.Uint8Guard.Method.decoding
#print axioms JsProof.Test262.Uint8Guard.Method.base64
#print axioms JsProof.Test262.Uint8Guard.Method.key
#print axioms JsProof.Test262.Uint8Guard.methods
#print axioms JsProof.Test262.Uint8Guard.Method.entry
#print axioms JsProof.Test262.Uint8Guard.Method.path
#print axioms JsProof.Test262.Uint8Guard.Method.attempt
#print axioms JsProof.Test262.Uint8Guard.bound
#print axioms JsProof.Test262.Uint8Guard.nonconstructor
#print axioms JsProof.Test262.Uint8Guard.new_rejected
#print axioms JsProof.Test262.Uint8Guard.brand
#print axioms JsProof.Test262.Uint8Guard.brand_iff
#print axioms JsProof.Test262.Uint8Guard.textInput
#print axioms JsProof.Test262.Uint8Guard.accepts
#print axioms JsProof.Test262.Uint8Guard.Alphabet
#print axioms JsProof.Test262.Uint8Guard.Handling
#print axioms JsProof.Test262.Uint8Guard.Config
#print axioms JsProof.Test262.Uint8Guard.key
#print axioms JsProof.Test262.Uint8Guard.wordValue
#print axioms JsProof.Test262.Uint8Guard.alphabet
#print axioms JsProof.Test262.Uint8Guard.handling
#print axioms JsProof.Test262.Uint8Guard.truth
#print axioms JsProof.Test262.Uint8Guard.last
#print axioms JsProof.Test262.Uint8Guard.finish
#print axioms JsProof.Test262.Uint8Guard.next
#print axioms JsProof.Test262.Uint8Guard.objectOptions
#print axioms JsProof.Test262.Uint8Guard.options
#print axioms JsProof.Test262.Uint8Guard.Reads
#print axioms JsProof.Test262.Uint8Guard.objectOptions_iff
#print axioms JsProof.Test262.Uint8Guard.Realm
#print axioms JsProof.Test262.Uint8Guard.Ready
#print axioms JsProof.Test262.Uint8Guard.settle
#print axioms JsProof.Test262.Uint8Guard.prepare
#print axioms JsProof.Test262.Uint8Guard.Prepared
#print axioms JsProof.Test262.Uint8Guard.prepare_iff
#print axioms JsProof.Test262.Uint8Guard.wrong_brand
#print axioms JsProof.Test262.Uint8Guard.no_coercion
#print axioms JsProof.Test262.Uint8Guard.after_read
#print axioms JsProof.Test262.Uint8Guard.after_throw
#print axioms JsProof.Test262.Uint8Guard.after_detach
#print axioms JsProof.Test262.Uint8Guard.ignored
#print axioms JsProof.Test262.Uint8Guard.Hook
#print axioms JsProof.Test262.Uint8Guard.Event
#print axioms JsProof.Test262.Uint8Guard.State
#print axioms JsProof.Test262.Uint8Guard.State.detach
#print axioms JsProof.Test262.Uint8Guard.optionObject
#print axioms JsProof.Test262.Uint8Guard.argument
#print axioms JsProof.Test262.Uint8Guard.target
#print axioms JsProof.Test262.Uint8Guard.badString
#print axioms JsProof.Test262.Uint8Guard.bomb
#print axioms JsProof.Test262.Uint8Guard.optionArg
#print axioms JsProof.Test262.Uint8Guard.fresh
#print axioms JsProof.Test262.Uint8Guard.call
#print axioms JsProof.Test262.Uint8Guard.realm
#print axioms JsProof.Test262.Uint8Guard.closed
#print axioms JsProof.Test262.Uint8Guard.access
#print axioms JsProof.Test262.Uint8Guard.invokes
#print axioms JsProof.Test262.Uint8Guard.first_abrupt
#print axioms JsProof.Test262.Uint8Guard.detach_now
#print axioms JsProof.Test262.Uint8Guard.brand_kept
#print axioms JsProof.Test262.Uint8Guard.disallowed
#print axioms JsProof.Test262.Uint8Guard.Method.argument
#print axioms JsProof.Test262.Uint8Guard.no_string_or_options
#print axioms JsProof.Test262.Uint8Guard.already_detached
#print axioms JsProof.Test262.Uint8Guard.detaching_getter
#print axioms JsProof.Test262.Uint8Guard.observes_detached
#print axioms JsProof.Test262.Uint8Guard.Profile
#print axioms JsProof.Test262.Uint8Guard.Program
#print axioms JsProof.Test262.Uint8Guard.Program.profile
#print axioms JsProof.Test262.Uint8Guard.Program.method
#print axioms JsProof.Test262.Uint8Guard.Program.seed
#print axioms JsProof.Test262.Uint8Guard.Program.legal
#print axioms JsProof.Test262.Uint8Guard.Program.valid
#print axioms JsProof.Test262.Uint8Guard.Program.detachCount
#print axioms JsProof.Test262.Uint8Guard.Program.nChecks
#print axioms JsProof.Test262.Uint8Guard.intrinsic
#print axioms JsProof.Test262.Uint8Guard.reference
#print axioms JsProof.Test262.Uint8Guard.method_read
#print axioms JsProof.Test262.Uint8Guard.Attempted
#print axioms JsProof.Test262.Uint8Guard.untouched
#print axioms JsProof.Test262.Uint8Guard.direct
#print axioms JsProof.Test262.Uint8Guard.during
#print axioms JsProof.Test262.Uint8Guard.following
#print axioms JsProof.Test262.Uint8Guard.Effects
#print axioms JsProof.Test262.Uint8Guard.Runs
#print axioms JsProof.Test262.Uint8Guard.effects
#print axioms JsProof.Test262.Uint8Guard.valid_iff
#print axioms JsProof.Test262.Uint8Guard.approved
#print axioms JsProof.Test262.Uint8Guard.approved_iff
#print axioms JsProof.Test262.Uint8Guard.Read.data
#print axioms JsProof.Test262.Uint8Guard.Read.letVar
#print axioms JsProof.Test262.Uint8Guard.Read.newView
#print axioms JsProof.Test262.Uint8Guard.Read.typed
#print axioms JsProof.Test262.Uint8Guard.Read.invoke
#print axioms JsProof.Test262.Uint8Guard.Read.throws
#print axioms JsProof.Test262.Uint8Guard.Read.assertion
#print axioms JsProof.Test262.Uint8Guard.Read.statement
#print axioms JsProof.Test262.Uint8Guard.Read.reset
#print axioms JsProof.Test262.Uint8Guard.Read.step
#print axioms JsProof.Test262.Uint8Guard.Read.raise
#print axioms JsProof.Test262.Uint8Guard.Read.getter
#print axioms JsProof.Test262.Uint8Guard.Read.trap
#print axioms JsProof.Test262.Uint8Guard.Read.empty
#print axioms JsProof.Test262.Uint8Guard.Read.nonString
#print axioms JsProof.Test262.Uint8Guard.Read.detach
#print axioms JsProof.Test262.Uint8Guard.Read.options
#print axioms JsProof.Test262.Uint8Guard.Read.transfer
#print axioms JsProof.Test262.Uint8Guard.Read.terms
#print axioms JsProof.Test262.Uint8Guard.Read.has
#print axioms JsProof.Test262.Uint8Guard.Read.numbers
#print axioms JsProof.Test262.Uint8Guard.Read.argument
#print axioms JsProof.Test262.Uint8Guard.Read.candidate
#print axioms JsProof.Test262.Uint8Guard.Read.consume
#print axioms JsProof.Test262.Uint8Guard.Read.consumed
#print axioms JsProof.Test262.Uint8Guard.lex
#print axioms JsProof.Test262.Uint8Guard.parse
#print axioms JsProof.Test262.Uint8Guard.parsed
#print axioms JsProof.Test262.Uint8Guard.Pass
#print axioms JsProof.Test262.Uint8Guard.verified
#print axioms JsProof.Test262.Uint8Guard.Pass.replay
#print axioms JsProof.Test262.Uint8Guard.Pass.effects
#print axioms JsProof.Test262.Uint8Guard.Tests.ctor
#print axioms JsProof.Test262.Uint8Guard.Tests.brand_before_storage
#print axioms JsProof.Test262.Uint8Guard.Tests.input_gate
