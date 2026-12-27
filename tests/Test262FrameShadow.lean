import Test262Frame
import Test262Reflexivity

/-! Local shadowing and free references. Formal writes are unsupported. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FrameScripts.Shadow

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem mapped_escape : checked r#"function callbackfn(v){v=3;return arguments[0];}var a=[5].map(callbackfn);assert.sameValue(a[0],3);"# = some false := by kernel_rfl

theorem mapped_stale : checked r#"function callbackfn(v){v=3;return arguments[0];}var a=[5].map(callbackfn);assert.sameValue(a[0],5);"# = some false := by kernel_rfl

theorem shadow_write : checked r#"var fresh=7;var out=[5].map(function(fresh){fresh=8;return fresh;});assert.sameValue(fresh,8);"# = some false := by kernel_rfl

theorem shadow_increment : checked r#"var fresh=7;var out=[5].map(function(fresh){fresh++;return fresh;});assert.sameValue(fresh,8);"# = some false := by kernel_rfl

theorem shadow_reads : checked r#"var fresh=7;var out=[5].map(function(fresh){return fresh;});assert.sameValue(out[0],5);assert.sameValue(fresh,7);"# = some true := by kernel_rfl

theorem shadow_wrong : checked r#"var fresh=7;var out=[5].map(function(fresh){return fresh;});assert.sameValue(out[0],7);"# = some false := by kernel_rfl

theorem missing_shadows_outer : checked r#"var absent=12;var out=[5].map(function(p,q,r,absent){return absent;});assert.sameValue(out[0],undefined);"# = some true := by kernel_rfl

theorem missing_as_outer : checked r#"var absent=12;var out=[5].map(function(p,q,r,absent){return absent;});assert.sameValue(out[0],12);"# = some false := by kernel_rfl

theorem unknown_free : checked r#"var out=[5].map(function(){return unknown;});assert.sameValue(out[0],undefined);"# = some false := by kernel_rfl

theorem unknown_update : checked r#"var out=[5].map(function(){unknown=3;return true;});assert.sameValue(out[0],true);"# = some false := by kernel_rfl

theorem arbitrary_safe : checked r#"var _Visit123=0;function cb(Incoming){_Visit123++;return Incoming;}var Found=[7,9].map(cb);assert.sameValue(_Visit123,2);assert.sameValue(Found[0],7);"# = some true := by kernel_rfl

end JsProof.Test262.FrameScripts.Shadow

#print axioms JsProof.Test262.FrameScripts.Shadow.mapped_escape
#print axioms JsProof.Test262.FrameScripts.Shadow.mapped_stale
#print axioms JsProof.Test262.FrameScripts.Shadow.shadow_write
#print axioms JsProof.Test262.FrameScripts.Shadow.shadow_increment
#print axioms JsProof.Test262.FrameScripts.Shadow.shadow_reads
#print axioms JsProof.Test262.FrameScripts.Shadow.shadow_wrong
#print axioms JsProof.Test262.FrameScripts.Shadow.missing_shadows_outer
#print axioms JsProof.Test262.FrameScripts.Shadow.missing_as_outer
#print axioms JsProof.Test262.FrameScripts.Shadow.unknown_free
#print axioms JsProof.Test262.FrameScripts.Shadow.unknown_update
#print axioms JsProof.Test262.FrameScripts.Shadow.arbitrary_safe
