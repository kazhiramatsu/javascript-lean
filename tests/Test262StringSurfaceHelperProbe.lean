import Test262StringSurfaceHelper
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringSurfaceHelper.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem probe_prototype : checked r#"var saved=String.prototype; verifyNotWritable(String,'prototype',null,function(){return 'other';}); if(String.prototype!==saved){throw new Test262Error('changed '+String.prototype);}"# = some true := by kernel_rfl

theorem probe_trial : checked r#"var item=new String('four');verifyNotWritable(item,'length',null,-1); if(item.length!==4){throw new Test262Error('unchanged');}"# = some true := by kernel_rfl

theorem probe_unchanged : checked r#"var item=new String('five');verifyNotWritable(item,'length',null,0); if(item.length!==0){throw new Test262Error('trial');}"# = some false := by kernel_rfl

theorem probe_strict : checked r#"verifyNotConfigurable(String,'prototype'); try{if((delete String.prototype)!==false){throw new Test262Error('deletion');}}catch(err){if(err instanceof Test262Error)throw err;assert(err instanceof TypeError);}"# = some true := by kernel_rfl

theorem probe_length : checked r#"var v=new String('x');verifyNotConfigurable(v,'length');try{if(delete v.length===true){throw new Test262Error('deletion');}}catch(err){if(err instanceof Test262Error)throw err;assert(err instanceof TypeError);}assert.sameValue(v.length,1);"# = some true := by kernel_rfl

end JsProof.Test262.StringSurfaceHelper.Controls

#print axioms JsProof.Test262.StringSurfaceHelper.Controls.probe_prototype
#print axioms JsProof.Test262.StringSurfaceHelper.Controls.probe_trial
#print axioms JsProof.Test262.StringSurfaceHelper.Controls.probe_unchanged
#print axioms JsProof.Test262.StringSurfaceHelper.Controls.probe_strict
#print axioms JsProof.Test262.StringSurfaceHelper.Controls.probe_length
