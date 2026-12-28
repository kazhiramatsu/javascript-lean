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

theorem bad_name : checked r#"var matcher=/u/;var result={length:1,index:0,0:'x',groups:{name:{toString:function(){return 'pq';},valueOf:function(){throw new Test262Error();}},empty:null}};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace]("xy","[$<name>,$<empty>]"),"[pq,]y");"# = some false := by kernel_rfl

theorem bad_infinite : checked r#"var matcher=/u/;var result={index:Infinity,0:''};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace]("xy","@"),"@xy");"# = some false := by kernel_rfl

theorem bad_count : checked r#"var matcher=/u/;var result={length:3,2:{toString:function(){return 'pq';},valueOf:function(){throw new Test262Error();}}};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace]("xy","[$1$2]"),"[undefinedpq]");"# = some false := by kernel_rfl

theorem bad_template : checked r#"var matcher=/u/;var result={index:0,0:'x',length:1,groups:'xyz'};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace]("xy","$<length>"),"2y");"# = some false := by kernel_rfl

theorem bad_harness : checked r#"var matcher=/u/;var result={get groups(){throw new Test262Error();}};matcher.exec=function(){return result;};assert.throws(TypeError,function(){matcher[Symbol.replace]("xy","@");});"# = some false := by kernel_rfl

theorem bad_null : checked r#"var matcher=/u/;var result={index:0,0:'x',length:1,groups:null};matcher.exec=function(){return result;};assert.throws(Test262Error,function(){matcher[Symbol.replace]("xy","@");});"# = some false := by kernel_rfl

end JsProof.Test262.RegExpResult.Controls

#print axioms JsProof.Test262.RegExpResult.Controls.bad_name
#print axioms JsProof.Test262.RegExpResult.Controls.bad_infinite
#print axioms JsProof.Test262.RegExpResult.Controls.bad_count
#print axioms JsProof.Test262.RegExpResult.Controls.bad_template
#print axioms JsProof.Test262.RegExpResult.Controls.bad_harness
#print axioms JsProof.Test262.RegExpResult.Controls.bad_null
