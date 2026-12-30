import Test262RegExpReplaceTrace
import Test262Reflexivity

/-! Kernel controls for normalized rows. Installation and the closed
definitions are checked separately in the source certificate. -/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000

namespace JsProof.Test262.RegExpReplaceTrace.Ordinary

private def localRows (ss : List String) : Option (List Command) := do
  let xs ← ss.mapM line
  loop ⟨[87,88,89,90],true,false⟩ 32 true [] (significant xs)

private def checked (ss : List String) := (localRows ss).map all

theorem single_hit : checked [
    r#"reset();"#,
    r#"execResult = [ P(["M"], 2),null ];"#,
    r#"lastIndexResult = [ ,, ];"#,
    r#"lastIndexExpected = [ 0, ];"#,
    r#"var ret = RegExp.prototype[Symbol.replace].call(myRegExp, target, "*");"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(ret, "WX*Z");"#,
    r#"assert.sameValue(log,"#,
    r#""get:flags,set:lastIndex," +"#,
    r#""get:exec,call:exec,get:result[0]," +"#,
    r#""get:exec,call:exec," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[groups],");"#,
    r#"stopObserve();"#] = some true := by kernel_rfl

theorem miss : checked [
    r#"reset();"#,
    r#"execResult = [ null ];"#,
    r#"lastIndexResult = [  ];"#,
    r#"lastIndexExpected = [ 0, ];"#,
    r#"var ret = RegExp.prototype[Symbol.replace].call(myRegExp, target, "*");"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(ret, "WXYZ");"#,
    r#"assert.sameValue(log,"#,
    r#""get:flags,set:lastIndex," +"#,
    r#""get:exec,call:exec,");"#,
    r#"stopObserve();"#] = some true := by kernel_rfl

theorem paired_unicode : checked [
    r#"reset();"#,
    r#"unicode = true;"#,
    r#"target = "X\ud80a\udc20YZ\ud80a";"#,
    r#"execResult = [ P([""], 0), P([""], 1), P([""], 2), P([""], 3), P([""], 4), null ];"#,
    r#"lastIndexResult = [ ,0,1,2,5,6, ];"#,
    r#"lastIndexExpected = [ 0,1,3,3,6,7 ];"#,
    r#"var ret = RegExp.prototype[Symbol.replace].call(myRegExp, target, "*");"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(ret, "*X*\ud80a*\udc20*Y*Z\ud80a");"#,
    r#"assert.sameValue(log,"#,
    r#""get:flags,set:lastIndex," +"#,
    r#""get:exec,call:exec,get:result[0],get:lastIndex,set:lastIndex," +"#,
    r#""get:exec,call:exec,get:result[0],get:lastIndex,set:lastIndex," +"#,
    r#""get:exec,call:exec,get:result[0],get:lastIndex,set:lastIndex," +"#,
    r#""get:exec,call:exec,get:result[0],get:lastIndex,set:lastIndex," +"#,
    r#""get:exec,call:exec,get:result[0],get:lastIndex,set:lastIndex," +"#,
    r#""get:exec,call:exec," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[groups]," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[groups]," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[groups]," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[groups]," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[groups],");"#,
    r#"stopObserve();"#] = some true := by kernel_rfl

theorem substitutions : checked [
    r#"reset();"#,
    r#"execResult = [ P(["", "d", "y"], 1, "DY"), null ];"#,
    r#"lastIndexResult = [ ,1, ];"#,
    r#"lastIndexExpected = [ 0,2, ];"#,
    r#"var ret = RegExp.prototype[Symbol.replace].call(myRegExp, target, "$&/$1/$2/$'/$`/$3");"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(ret, "WDY/d/y/Z/W/$3Z");"#,
    r#"assert.sameValue(log,"#,
    r#""get:flags,set:lastIndex," +"#,
    r#""get:exec,call:exec,get:result[0],get:lastIndex,set:lastIndex," +"#,
    r#""get:exec,call:exec," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[1],get:result[2],get:result[groups],");"#,
    r#"stopObserve();"#] = some true := by kernel_rfl

theorem not_global : checked [
    r#"reset();"#,
    r#"global = false;"#,
    r#"execResult = [ P(["Y"],2) ];"#,
    r#"lastIndexResult = [  ];"#,
    r#"lastIndexExpected = [  ];"#,
    r#"var ret = RegExp.prototype[Symbol.replace].call(myRegExp, target, "*");"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(ret, "WX*Z");"#,
    r#"assert.sameValue(log,"#,
    r#""get:flags," +"#,
    r#""get:exec,call:exec," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[groups],");"#,
    r#"stopObserve();"#] = some true := by kernel_rfl

theorem backwards : checked [
    r#"reset();"#,
    r#"execResult = [ P(["a"],2),P(["b"],0),null ];"#,
    r#"lastIndexResult = [ ,, ];"#,
    r#"lastIndexExpected = [ 0, ];"#,
    r#"var ret = RegExp.prototype[Symbol.replace].call(myRegExp, target, "*");"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(ret, "WX*Z");"#,
    r#"assert.sameValue(log,"#,
    r#""get:flags,set:lastIndex," +"#,
    r#""get:exec,call:exec,get:result[0]," +"#,
    r#""get:exec,call:exec,get:result[0]," +"#,
    r#""get:exec,call:exec," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[groups]," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[groups],");"#,
    r#"stopObserve();"#] = some true := by kernel_rfl

theorem offset_clamp : checked [
    r#"reset();"#,
    r#"execResult = [ P(["ABCD"],29),null ];"#,
    r#"lastIndexResult = [ ,, ];"#,
    r#"lastIndexExpected = [ 0, ];"#,
    r#"var ret = RegExp.prototype[Symbol.replace].call(myRegExp, target, "*");"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(ret, "WXYZ*");"#,
    r#"assert.sameValue(log,"#,
    r#""get:flags,set:lastIndex," +"#,
    r#""get:exec,call:exec,get:result[0]," +"#,
    r#""get:exec,call:exec," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[groups],");"#,
    r#"stopObserve();"#] = some true := by kernel_rfl

theorem overshoot : checked [
    r#"reset();"#,
    r#"execResult = [ P(["AYB"],2),null ];"#,
    r#"lastIndexResult = [ ,, ];"#,
    r#"lastIndexExpected = [ 0, ];"#,
    r#"var ret = RegExp.prototype[Symbol.replace].call(myRegExp, target, "*");"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(ret, "WX*");"#,
    r#"assert.sameValue(log,"#,
    r#""get:flags,set:lastIndex," +"#,
    r#""get:exec,call:exec,get:result[0]," +"#,
    r#""get:exec,call:exec," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[groups],");"#,
    r#"stopObserve();"#] = some true := by kernel_rfl

theorem zero_length : checked [
    r#"reset();"#,
    r#"execResult = [ P([""],3),null ];"#,
    r#"lastIndexResult = [ ,2, ];"#,
    r#"lastIndexExpected = [ 0,3, ];"#,
    r#"var ret = RegExp.prototype[Symbol.replace].call(myRegExp, target, "*");"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(ret, "WXY*Z");"#,
    r#"assert.sameValue(log,"#,
    r#""get:flags,set:lastIndex," +"#,
    r#""get:exec,call:exec,get:result[0],get:lastIndex,set:lastIndex," +"#,
    r#""get:exec,call:exec," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[groups],");"#,
    r#"stopObserve();"#] = some true := by kernel_rfl

theorem custom_callback : checked [
    r#"reset();"#,
    r#"execResult = [ P(["", "d", "y"], 1, "DY"), null ];"#,
    r#"lastIndexResult = [ ,1, ];"#,
    r#"lastIndexExpected = [ 0,2, ];"#,
    r#"function replaceFunc(...args) {"#,
    r#"log += "call:replaceFunc,";"#,
    r#"assert.sameValue(args.length, 5);"#,
    r#"assert.sameValue(args[0], "DY");"#,
    r#"assert.sameValue(args[1], "d");"#,
    r#"assert.sameValue(args[2], "y");"#,
    r#"assert.sameValue(args[3], 1);"#,
    r#"assert.sameValue(args[4], target);"#,
    r#"return "*";"#,
    r#"}"#,
    r#"var ret = RegExp.prototype[Symbol.replace].call(myRegExp, target, replaceFunc);"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(ret, "W*Z");"#,
    r#"assert.sameValue(log,"#,
    r#""get:flags,set:lastIndex," +"#,
    r#""get:exec,call:exec,get:result[0],get:lastIndex,set:lastIndex," +"#,
    r#""get:exec,call:exec," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[1],get:result[2],get:result[groups]," +"#,
    r#""call:replaceFunc,");"#,
    r#"stopObserve();"#] = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpReplaceTrace.Ordinary.single_hit
#print axioms JsProof.Test262.RegExpReplaceTrace.Ordinary.miss
#print axioms JsProof.Test262.RegExpReplaceTrace.Ordinary.paired_unicode
#print axioms JsProof.Test262.RegExpReplaceTrace.Ordinary.substitutions
#print axioms JsProof.Test262.RegExpReplaceTrace.Ordinary.not_global
#print axioms JsProof.Test262.RegExpReplaceTrace.Ordinary.backwards
#print axioms JsProof.Test262.RegExpReplaceTrace.Ordinary.offset_clamp
#print axioms JsProof.Test262.RegExpReplaceTrace.Ordinary.overshoot
#print axioms JsProof.Test262.RegExpReplaceTrace.Ordinary.zero_length
#print axioms JsProof.Test262.RegExpReplaceTrace.Ordinary.custom_callback

end JsProof.Test262.RegExpReplaceTrace.Ordinary
