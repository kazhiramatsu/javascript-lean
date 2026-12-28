import Test262RegExpResult
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpResult.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem stop_index : checked r#"var matcher=/u/;var result={index:{valueOf:function(){throw new Test262Error();}}};matcher.exec=function(){return result;};assert.throws(Test262Error,function(){matcher[Symbol.replace]("xy","@");});"# = some true := by kernel_rfl

theorem stop_count : checked r#"var matcher=/u/;var result={get length(){throw new Test262Error();}};matcher.exec=function(){return result;};assert.throws(Test262Error,function(){matcher[Symbol.replace]("xy","@");});"# = some true := by kernel_rfl

theorem stop_match : checked r#"var matcher=/u/;var result={get 0(){throw new Test262Error();}};matcher.exec=function(){return result;};assert.throws(Test262Error,function(){matcher[Symbol.replace]("xy","@");});"# = some true := by kernel_rfl

theorem stop_capture : checked r#"var matcher=/u/;var result={length:2,get 1(){throw new Test262Error();}};matcher.exec=function(){return result;};assert.throws(Test262Error,function(){matcher[Symbol.replace]("xy","@");});"# = some true := by kernel_rfl

theorem stop_missing : checked r#"var matcher=/u/;var result={length:2,1:{toString:function(){throw new Test262Error();}}};matcher.exec=function(){return result;};assert.throws(Test262Error,function(){matcher[Symbol.replace]("xy","@");});"# = some true := by kernel_rfl

theorem stop_groups : checked r#"var matcher=/u/;var result={get groups(){throw new Test262Error();}};matcher.exec=function(){return result;};assert.throws(Test262Error,function(){matcher[Symbol.replace]("xy","@");});"# = some true := by kernel_rfl

theorem stop_null : checked r#"var matcher=/u/;var result={index:0,0:'x',length:1,groups:null};matcher.exec=function(){return result;};assert.throws(TypeError,function(){matcher[Symbol.replace]("xy","@");});"# = some true := by kernel_rfl

theorem stop_member : checked r#"var matcher=/u/;var result={index:0,0:'x',length:1,groups:{get poison(){throw new Test262Error();}}};matcher.exec=function(){return result;};assert.throws(Test262Error,function(){matcher[Symbol.replace]("xy","$<poison>");});"# = some true := by kernel_rfl

theorem stop_converted : checked r#"var matcher=/u/;var result={index:0,0:'x',length:1,groups:{p:{toString:function(){throw new Test262Error();}}}};matcher.exec=function(){return result;};assert.throws(Test262Error,function(){matcher[Symbol.replace]("xy","$<p>");});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpResult.Controls

#print axioms JsProof.Test262.RegExpResult.Controls.stop_index
#print axioms JsProof.Test262.RegExpResult.Controls.stop_count
#print axioms JsProof.Test262.RegExpResult.Controls.stop_match
#print axioms JsProof.Test262.RegExpResult.Controls.stop_capture
#print axioms JsProof.Test262.RegExpResult.Controls.stop_missing
#print axioms JsProof.Test262.RegExpResult.Controls.stop_groups
#print axioms JsProof.Test262.RegExpResult.Controls.stop_null
#print axioms JsProof.Test262.RegExpResult.Controls.stop_member
#print axioms JsProof.Test262.RegExpResult.Controls.stop_converted
