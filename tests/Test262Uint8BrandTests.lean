import Test262Uint8Brand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.Uint8Brand.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



open TypedArrays

def read (src : String) : Option Program := (lex src).toOption.bind parse

def hex : Program := ⟨.hex,3,.uint8⟩
def base : Program := ⟨.base64,7,.uint8⟩

example : read "var toHex=Uint8Array.prototype.toHex;testWithTypedArrayConstructors(function(TA,makeCtorArg){if(TA===Uint8Array)return;var sample=new TA(makeCtorArg(3));assert.throws(TypeError,function(){Uint8Array.prototype.toHex.call(sample);});});assert.throws(TypeError,function(){Uint8Array.prototype.toHex.call([]);});assert.throws(TypeError,function(){toHex();});" = some hex := by kernel_rfl
example : read "var toBase64=Uint8Array.prototype.toBase64;var options={};Object.defineProperty(options,\"alphabet\",{get:function(){throw new Test262Error(\"options.alphabet accessed despite incompatible receiver\");}});testWithTypedArrayConstructors(function(TA,makeCtorArg){if(TA===Uint8Array)return;var sample=new TA(makeCtorArg(7));assert.throws(TypeError,function(){Uint8Array.prototype.toBase64.call(sample,options);});},null,[\"passthrough\"]);assert.throws(TypeError,function(){Uint8Array.prototype.toBase64.call([],options);},null,[\"passthrough\"]);assert.throws(TypeError,function(){toBase64(options);},null,[\"passthrough\"]);" = some base := by kernel_rfl
example : read "var toHex=Uint8Array.prototype.toHex;testWithTypedArrayConstructors(function(TA,makeCtorArg){if(TA===Int8Array)return;var sample=new TA(makeCtorArg(3));assert.throws(TypeError,function(){Uint8Array.prototype.toHex.call(sample);});});assert.throws(TypeError,function(){Uint8Array.prototype.toHex.call([]);});assert.throws(TypeError,function(){toHex();});" =
    some {hex with skip := .int8} := by kernel_rfl
example : Runs hex := approved_iff.mp (by kernel_rfl)
example : Runs base := approved_iff.mp (by kernel_rfl)
example : ¬Runs {base with skip := .clamped} := by
  intro bad
  have no := approved_iff.mpr bad
  cases no
example : approved {hex with skip := .int8} = false := by kernel_rfl
example : approved {hex with count := 4097} = false := by kernel_rfl
example : approved {hex with count := 4096} = true := by kernel_rfl
example : approved {base with count := 0} = true := by kernel_rfl
example : hex.assertions = 74 := by kernel_rfl
example : base.assertions = 11 := by kernel_rfl
example : hex.callbacks = 80 := by kernel_rfl
example : base.callbacks = 10 := by kernel_rfl
example : Uint8Guard.brand (hex.env .clamped .passthrough).slots Uint8Guard.target = false := by kernel_rfl
example : Uint8Guard.brand (hex.env .uint8 .passthrough).slots Uint8Guard.target = true := by kernel_rfl
example : Uint8Guard.brand (hex.env .bigUint64 .passthrough).slots Uint8Guard.target = false := by kernel_rfl
example : Uint8Guard.brand (base.env .int8 .passthrough).slots Uint8Guard.target = false := by kernel_rfl
example : Uint8Guard.brand (base.env .float16 .passthrough).slots Uint8Guard.target = false := by kernel_rfl
#guard read "var toHex=Uint8Array.prototype.toHex;testWithTypedArrayConstructors(function(TA,makeCtorArg){if(TA===Uint8Array)return;var sample=new TA(makeCtorArg(3));assert.throws(TypeError,function(){Uint8Array.prototype.toHex.call(sample);});});assert.throws(TypeError,function(){Uint8Array.prototype.toHex.call([]);});assert.throws(TypeError,function(){toHex();});x;" == none
#guard read "var toHex=Uint8Array.prototype.toHex;testWithTypedArrayConstructors(function(TA,makeCtorArg){if(TA===Uint8Array)return;var sample=new TA(makeCtorArg(3));assert.throws(TypeError,function(){Uint8Array.prototype.toHex.call(sample);});});assert.throws(TypeError,function(){Uint8Array.prototype.toHex.call(sample);});assert.throws(TypeError,function(){toHex();});" == none
#guard read "var toHex=Uint8Array.prototype.toHex;testWithTypedArrayConstructors(function(TA,makeCtorArg){if(TA=Uint8Array)return;var sample=new TA(makeCtorArg(3));assert.throws(TypeError,function(){Uint8Array.prototype.toHex.call(sample);});});assert.throws(TypeError,function(){Uint8Array.prototype.toHex.call([]);});assert.throws(TypeError,function(){toHex();});" == none
#guard read "var toHex=Uint8Array.prototype.toHex;testWithTypedArrayConstructors(function(TA,makeCtorArg){if(TA===Uint8Array)return\n;var sample=new TA(makeCtorArg(3));assert.throws(TypeError,function(){Uint8Array.prototype.toHex.call(sample);});});assert.throws(TypeError,function(){Uint8Array.prototype.toHex.call([]);});assert.throws(TypeError,function(){toHex();});" == none
#guard read "var toHex=Uint8Array.prototype.toHex;testWithTypedArrayConstructors(function(TC,makeCtorArg){if(TA===Uint8Array)return;var sample=new TA(makeCtorArg(3));assert.throws(TypeError,function(){Uint8Array.prototype.toHex.call(sample);});});assert.throws(TypeError,function(){Uint8Array.prototype.toHex.call([]);});assert.throws(TypeError,function(){toHex();});" == none
#guard read "var toHex=Uint8Array.prototype.toHex;testWithTypedArrayConstructors(function(TA,makeCtorArg){if(TA===Uint8Array)return;var sample=TA(makeCtorArg(3));assert.throws(TypeError,function(){Uint8Array.prototype.toHex.call(sample);});});assert.throws(TypeError,function(){Uint8Array.prototype.toHex.call([]);});assert.throws(TypeError,function(){toHex();});" == none
#guard read "var toHex=Uint8Array.prototype.toHex;testWithTypedArrayConstructors(function(TA,makeCtorArg){if(TA===Uint8Array)return;var sample=new TA(makeCtorArg(3));assert.throws(Error,function(){Uint8Array.prototype.toHex.call(sample);});});assert.throws(TypeError,function(){Uint8Array.prototype.toHex.call([]);});assert.throws(TypeError,function(){toHex();});" == none
#guard read "var toBase64=Uint8Array.prototype.toBase64;var options={};Object.defineProperty(options,\"alphabet\",{get:function(){throw\nnew Test262Error(\"options.alphabet accessed despite incompatible receiver\");}});testWithTypedArrayConstructors(function(TA,makeCtorArg){if(TA===Uint8Array)return;var sample=new TA(makeCtorArg(7));assert.throws(TypeError,function(){Uint8Array.prototype.toBase64.call(sample,options);});},null,[\"passthrough\"]);assert.throws(TypeError,function(){Uint8Array.prototype.toBase64.call([],options);},null,[\"passthrough\"]);assert.throws(TypeError,function(){toBase64(options);},null,[\"passthrough\"]);" == none
#guard read "var toBase64=Uint8Array.prototype.toBase64;var options={};Object.defineProperty(options,\"omitPadding\",{get:function(){throw new Test262Error(\"options.alphabet accessed despite incompatible receiver\");}});testWithTypedArrayConstructors(function(TA,makeCtorArg){if(TA===Uint8Array)return;var sample=new TA(makeCtorArg(7));assert.throws(TypeError,function(){Uint8Array.prototype.toBase64.call(sample,options);});},null,[\"passthrough\"]);assert.throws(TypeError,function(){Uint8Array.prototype.toBase64.call([],options);},null,[\"passthrough\"]);assert.throws(TypeError,function(){toBase64(options);},null,[\"passthrough\"]);" == none
#guard read "var toBase64=Uint8Array.prototype.toBase64;var options={};Object.defineProperty(options,\"alphabet\",{get:function(){throw new Test262Error(\"options.alphabet accessed despite incompatible receiver\");}});testWithTypedArrayConstructors(function(TA,makeCtorArg){if(TA===Uint8Array)return;var sample=new TA(makeCtorArg(7));assert.throws(TypeError,function(){Uint8Array.prototype.toBase64.call(sample,{});});},null,[\"passthrough\"]);assert.throws(TypeError,function(){Uint8Array.prototype.toBase64.call([],options);},null,[\"passthrough\"]);assert.throws(TypeError,function(){toBase64(options);},null,[\"passthrough\"]);" == none
#guard read "var toBase64=Uint8Array.prototype.toBase64;var options={};Object.defineProperty(options,\"alphabet\",{get:function(){throw new Test262Error(\"options.alphabet accessed despite incompatible receiver\");}});testWithTypedArrayConstructors(function(TA,makeCtorArg){if(TA===Uint8Array)return;var sample=new TA(makeCtorArg(7));assert.throws(TypeError,function(){Uint8Array.prototype.toBase64.call(sample,options);});});assert.throws(TypeError,function(){Uint8Array.prototype.toBase64.call([],options);},null,[\"passthrough\"]);assert.throws(TypeError,function(){toBase64(options);},null,[\"passthrough\"]);" == none
#guard read "var toBase64=Uint8Array.prototype.toBase64;var options={};Object.defineProperty(options,\"alphabet\",{get:function(){throw new Test262Error(\"options.alphabet accessed despite incompatible receiver\");}});testWithTypedArrayConstructors(function(TA,makeCtorArg){if(TA===Uint8Array)return;var sample=new TA(makeCtorArg(7));assert.throws(TypeError,function(){Uint8Array.prototype.toBase64.call(sample,options);});},null,[\"other\"]);assert.throws(TypeError,function(){Uint8Array.prototype.toBase64.call([],options);},null,[\"passthrough\"]);assert.throws(TypeError,function(){toBase64(options);},null,[\"passthrough\"]);" == none
#guard read "var toBase64=Uint8Array.prototype.toBase64;var options={};Object.defineProperty(options,\"alphabet\",{set:function(){throw new Test262Error(\"options.alphabet accessed despite incompatible receiver\");}});testWithTypedArrayConstructors(function(TA,makeCtorArg){if(TA===Uint8Array)return;var sample=new TA(makeCtorArg(7));assert.throws(TypeError,function(){Uint8Array.prototype.toBase64.call(sample,options);});},null,[\"passthrough\"]);assert.throws(TypeError,function(){Uint8Array.prototype.toBase64.call([],options);},null,[\"passthrough\"]);assert.throws(TypeError,function(){toBase64(options);},null,[\"passthrough\"]);" == none
#guard read "var toBase64=Uint8Array.prototype.toBase64;var options={};Object.defineProperty(options,\"alphabet\",{get:function(){throw new Test262Error(\"options.alphabet accessed despite incompatible receiver\");}});testWithTypedArrayConstructors(function(TA,makeCtorArg){if(TA===Uint8Array)return;var sample=new TA(makeCtorArg(7));assert.throws(TypeError,function(){Uint8Array.prototype.toBase64.call(sample,options);});},null,[\"passthrough\"]);assert.throws(TypeError,function(){Uint8Array.prototype.toBase64.call(1,options);},null,[\"passthrough\"]);assert.throws(TypeError,function(){toBase64(options);},null,[\"passthrough\"]);" == none
#guard read "var toBase64=Uint8Array.prototype.toBase64;var options={};Object.defineProperty(options,\"alphabet\",{get:function(){throw new Test262Error(\"options.alphabet accessed despite incompatible receiver\");}});testWithTypedArrayConstructors(function(TA,makeCtorArg){if(TA===Uint8Array)return;var sample=new TA(makeCtorArg(7));assert.throws(TypeError,function(){Uint8Array.prototype.toBase64.call(sample,options);});},null,[\"passthrough\"]);assert.throws(TypeError,function(){Uint8Array.prototype.toBase64.call([],options);},null,[\"passthrough\"]);assert.throws(TypeError,function(){toHex(options);},null,[\"passthrough\"]);" == none

end JsProof.Test262.Uint8Brand.Tests

#print axioms JsProof.Test262.Uint8Brand.Format
#print axioms JsProof.Test262.Uint8Brand.Format.method
#print axioms JsProof.Test262.Uint8Brand.Format.options
#print axioms JsProof.Test262.Uint8Brand.Format.selection
#print axioms JsProof.Test262.Uint8Brand.Format.needs
#print axioms JsProof.Test262.Uint8Brand.Program
#print axioms JsProof.Test262.Uint8Brand.Program.request
#print axioms JsProof.Test262.Uint8Brand.Program.size
#print axioms JsProof.Test262.Uint8Brand.Program.layout
#print axioms JsProof.Test262.Uint8Brand.Program.launch
#print axioms JsProof.Test262.Uint8Brand.Program.env
#print axioms JsProof.Test262.Uint8Brand.receiver_read
#print axioms JsProof.Test262.Uint8Brand.receiver_validate
#print axioms JsProof.Test262.Uint8Brand.receiver_brand
#print axioms JsProof.Test262.Uint8Brand.Program.stops
#print axioms JsProof.Test262.Uint8Brand.stops_iff
#print axioms JsProof.Test262.Uint8Brand.incompatible_iff
#print axioms JsProof.Test262.Uint8Brand.ordinary_array
#print axioms JsProof.Test262.Uint8Brand.unbound
#print axioms JsProof.Test262.Uint8Brand.numeric
#print axioms JsProof.Test262.Uint8Brand.Program.methods
#print axioms JsProof.Test262.Uint8Brand.Program.callbacks
#print axioms JsProof.Test262.Uint8Brand.Program.assertions
#print axioms JsProof.Test262.Uint8Brand.sizes
#print axioms JsProof.Test262.Uint8Brand.Callback
#print axioms JsProof.Test262.Uint8Brand.Callback.invoked
#print axioms JsProof.Test262.Uint8Brand.Callback.must_skip
#print axioms JsProof.Test262.Uint8Brand.callback
#print axioms JsProof.Test262.Uint8Brand.Runs
#print axioms JsProof.Test262.Uint8Brand.approved
#print axioms JsProof.Test262.Uint8Brand.uint8_mem
#print axioms JsProof.Test262.Uint8Brand.approved_iff
#print axioms JsProof.Test262.Uint8Brand.Runs.effects
#print axioms JsProof.Test262.Uint8Brand.if_not_skipped
#print axioms JsProof.Test262.Uint8Brand.Read.ctor
#print axioms JsProof.Test262.Uint8Brand.Read.options
#print axioms JsProof.Test262.Uint8Brand.Read.direct
#print axioms JsProof.Test262.Uint8Brand.Read.path
#print axioms JsProof.Test262.Uint8Brand.Read.invocation
#print axioms JsProof.Test262.Uint8Brand.Read.extra
#print axioms JsProof.Test262.Uint8Brand.Read.terms
#print axioms JsProof.Test262.Uint8Brand.Read.candidate
#print axioms JsProof.Test262.Uint8Brand.lex
#print axioms JsProof.Test262.Uint8Brand.parse
#print axioms JsProof.Test262.Uint8Brand.parsed
#print axioms JsProof.Test262.Uint8Brand.Pass
#print axioms JsProof.Test262.Uint8Brand.verified
#print axioms JsProof.Test262.Uint8Brand.Pass.replay
#print axioms JsProof.Test262.Uint8Brand.Pass.effects
