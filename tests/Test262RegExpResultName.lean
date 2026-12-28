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

theorem name_repeated : checked r#"var matcher=/u/;var result={length:1,index:0,0:'x',groups:{name:{toString:function(){return 'pq';},valueOf:function(){throw new Test262Error();}},empty:null}};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace]("xy","[$<name>,$<empty>,$<name>]"),"[pq,null,pq]y");"# = some true := by kernel_rfl

theorem name_two : checked r#"var matcher=/u/;var result={length:1,index:0,0:'x',groups:{name:{toString:function(){return 'pq';},valueOf:function(){throw new Test262Error();}},empty:null}};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace]("xy","$<name>"),"pqy");assert.sameValue(matcher[Symbol.replace]('x','[$<empty>]'),'[null]');"# = some true := by kernel_rfl

theorem name_box : checked r#"var matcher=/u/;var result={index:0,0:'x',length:1,groups:'xyz'};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace]("xy","$<length>$<2>"),"3zy");"# = some true := by kernel_rfl

theorem name_box_skipped : checked r#"var matcher=/u/;var result={index:0,0:'x',length:1,groups:'xyz'};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace]("xy","$<length>$<2>"),"3y");"# = some false := by kernel_rfl

theorem name_escaped : checked r#"var matcher=/u/;var result={index:0,0:'x',length:1,groups:{get on(){throw new Test262Error();}}};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace]("xy","$$<on>"),"$<on>y");"# = some true := by kernel_rfl

theorem name_absent : checked r#"var matcher=/u/;var result={index:0,0:'x',length:1};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace]("xy","<$<other>>"),"<$<other>>y");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpResult.Controls

#print axioms JsProof.Test262.RegExpResult.Controls.name_repeated
#print axioms JsProof.Test262.RegExpResult.Controls.name_two
#print axioms JsProof.Test262.RegExpResult.Controls.name_box
#print axioms JsProof.Test262.RegExpResult.Controls.name_box_skipped
#print axioms JsProof.Test262.RegExpResult.Controls.name_escaped
#print axioms JsProof.Test262.RegExpResult.Controls.name_absent
