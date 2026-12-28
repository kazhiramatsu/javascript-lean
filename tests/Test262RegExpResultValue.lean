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

theorem value_indices : checked r#"var matcher=/u/;var result={length:{valueOf:function(){return 3.9;}},0:'',1:'Q',2:'R',3:'S',index:0};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace]("xy","$1$2$3"),"QR$3xy");"# = some true := by kernel_rfl

theorem value_convert : checked r#"var matcher=/u/;var result={length:3,2:{toString:function(){return 'pq';},valueOf:function(){throw new Test262Error();}}};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace]("xy","[$1$2]"),"[pq]");"# = some true := by kernel_rfl

theorem value_matched : checked r#"var matcher=/u/;var result={length:1,0:{toString:function(){return 'pq';},valueOf:function(){throw new Test262Error();}},index:0};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace]("xyz","[$&]"),"[pq]z");"# = some true := by kernel_rfl

theorem value_positive : checked r#"var matcher=/u/;var result={length:1,index:Infinity,0:'abc'};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace]("xy","@"),"xy@");"# = some true := by kernel_rfl

theorem value_negative : checked r#"var matcher=/u/;var result={length:1,index:-Infinity,0:'x'};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace]("xy","@"),"@y");"# = some true := by kernel_rfl

theorem value_short : checked r#"var matcher=/u/;var result={index:0,0:'x',length:1,get 1(){throw new Test262Error();}};matcher.exec=function(){return result;};assert.sameValue(matcher[Symbol.replace]("xy","$1"),"$1y");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpResult.Controls

#print axioms JsProof.Test262.RegExpResult.Controls.value_indices
#print axioms JsProof.Test262.RegExpResult.Controls.value_convert
#print axioms JsProof.Test262.RegExpResult.Controls.value_matched
#print axioms JsProof.Test262.RegExpResult.Controls.value_positive
#print axioms JsProof.Test262.RegExpResult.Controls.value_negative
#print axioms JsProof.Test262.RegExpResult.Controls.value_short
