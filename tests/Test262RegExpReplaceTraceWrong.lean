import Test262RegExpReplaceTrace
import Test262Reflexivity

/-! Kernel controls for normalized rows. Installation and the closed
definitions are checked separately in the source certificate. -/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000

namespace JsProof.Test262.RegExpReplaceTrace.Wrong

private def localRows (ss : List String) : Option (List Command) := do
  let xs ← ss.mapM line
  loop ⟨[87,88,89,90],true,false⟩ 32 true [] (significant xs)

private def checked (ss : List String) := (localRows ss).map all

theorem stale_zero : checked [
    r#"reset();"#,
    r#"execResult = [ P(["", "d", "y"], 1, "DY"), null ];"#,
    r#"lastIndexResult = [ ,1, ];"#,
    r#"lastIndexExpected = [ 0,2, ];"#,
    r#"function replaceFunc(...args) {"#,
    r#"log += "call:replaceFunc,";"#,
    r#"assert.sameValue(args.length, 5);"#,
    r#"assert.sameValue(args[0], "");"#,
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
    r#"stopObserve();"#] = some false := by kernel_rfl

theorem wrong_argument_count : checked [
    r#"reset();"#,
    r#"execResult = [ P(["", "d", "y"], 1, "DY"), null ];"#,
    r#"lastIndexResult = [ ,1, ];"#,
    r#"lastIndexExpected = [ 0,2, ];"#,
    r#"function replaceFunc(...args) {"#,
    r#"log += "call:replaceFunc,";"#,
    r#"assert.sameValue(args.length, 4);"#,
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
    r#"stopObserve();"#] = some false := by kernel_rfl

theorem wrong_position : checked [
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
    r#"assert.sameValue(args[3], 2);"#,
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
    r#"stopObserve();"#] = some false := by kernel_rfl

theorem bad_initial_write : checked [
    r#"reset();"#,
    r#"execResult = [ P(["M"], 2),null ];"#,
    r#"lastIndexResult = [ ,, ];"#,
    r#"lastIndexExpected = [ 1, ];"#,
    r#"var ret = RegExp.prototype[Symbol.replace].call(myRegExp, target, "*");"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(ret, "WX*Z");"#,
    r#"assert.sameValue(log,"#,
    r#""get:flags,set:lastIndex," +"#,
    r#""get:exec,call:exec,get:result[0]," +"#,
    r#""get:exec,call:exec," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[groups],");"#,
    r#"stopObserve();"#] = some false := by kernel_rfl

theorem reversed_proxy : checked [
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
    r#""get:result[0],get:result[length],get:result[index],get:result[groups],");"#,
    r#"stopObserve();"#] = some false := by kernel_rfl

theorem unicode_split : checked [
    r#"reset();"#,
    r#"unicode = true;"#,
    r#"target = "X\ud80a\udc20YZ\ud80a";"#,
    r#"execResult = [ P([""], 0), P([""], 1), P([""], 2), P([""], 3), P([""], 4), null ];"#,
    r#"lastIndexResult = [ ,0,1,2,5,6, ];"#,
    r#"lastIndexExpected = [ 0,1,2,3,6,7 ];"#,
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
    r#"stopObserve();"#] = some false := by kernel_rfl

theorem earlier_input : checked [
    r#"reset();"#,
    r#"execResult = [ P(["", "d", "y"], 1, "DY"), null ];"#,
    r#"lastIndexResult = [ ,1, ];"#,
    r#"lastIndexExpected = [ 0,2, ];"#,
    r#"var ret = RegExp.prototype[Symbol.replace].call(myRegExp, target, "$&/$1/$2/$'/$`/$3");"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(ret, "W/d/y/Z/W/$3Z");"#,
    r#"assert.sameValue(log,"#,
    r#""get:flags,set:lastIndex," +"#,
    r#""get:exec,call:exec,get:result[0],get:lastIndex,set:lastIndex," +"#,
    r#""get:exec,call:exec," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[1],get:result[2],get:result[groups],");"#,
    r#"stopObserve();"#] = some false := by kernel_rfl

theorem extra_write : checked [
    r#"reset();"#,
    r#"global = false;"#,
    r#"execResult = [ P(["Y"],2) ];"#,
    r#"lastIndexResult = [  ];"#,
    r#"lastIndexExpected = [  ];"#,
    r#"var ret = RegExp.prototype[Symbol.replace].call(myRegExp, target, "*");"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(ret, "WX*Z");"#,
    r#"assert.sameValue(log,"#,
    r#""get:flags,set:lastIndex," +"#,
    r#""get:exec,call:exec," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[groups],");"#,
    r#"stopObserve();"#] = some false := by kernel_rfl

theorem second_insert : checked [
    r#"reset();"#,
    r#"execResult = [ P(["a"],2),P(["b"],0),null ];"#,
    r#"lastIndexResult = [ ,, ];"#,
    r#"lastIndexExpected = [ 0, ];"#,
    r#"var ret = RegExp.prototype[Symbol.replace].call(myRegExp, target, "*");"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(ret, "*X*Z");"#,
    r#"assert.sameValue(log,"#,
    r#""get:flags,set:lastIndex," +"#,
    r#""get:exec,call:exec,get:result[0]," +"#,
    r#""get:exec,call:exec,get:result[0]," +"#,
    r#""get:exec,call:exec," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[groups]," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[groups],");"#,
    r#"stopObserve();"#] = some false := by kernel_rfl

theorem additional_getter : checked [
    r#"reset();"#,
    r#"execResult = [ null ];"#,
    r#"lastIndexResult = [  ];"#,
    r#"lastIndexExpected = [ 0, ];"#,
    r#"var ret = RegExp.prototype[Symbol.replace].call(myRegExp, target, "*");"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(ret, "WXYZ");"#,
    r#"assert.sameValue(log,"#,
    r#""get:flags,get:unicode,set:lastIndex," +"#,
    r#""get:exec,call:exec,");"#,
    r#"stopObserve();"#] = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpReplaceTrace.Wrong.stale_zero
#print axioms JsProof.Test262.RegExpReplaceTrace.Wrong.wrong_argument_count
#print axioms JsProof.Test262.RegExpReplaceTrace.Wrong.wrong_position
#print axioms JsProof.Test262.RegExpReplaceTrace.Wrong.bad_initial_write
#print axioms JsProof.Test262.RegExpReplaceTrace.Wrong.reversed_proxy
#print axioms JsProof.Test262.RegExpReplaceTrace.Wrong.unicode_split
#print axioms JsProof.Test262.RegExpReplaceTrace.Wrong.earlier_input
#print axioms JsProof.Test262.RegExpReplaceTrace.Wrong.extra_write
#print axioms JsProof.Test262.RegExpReplaceTrace.Wrong.second_insert
#print axioms JsProof.Test262.RegExpReplaceTrace.Wrong.additional_getter

end JsProof.Test262.RegExpReplaceTrace.Wrong
