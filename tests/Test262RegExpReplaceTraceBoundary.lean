import Test262RegExpReplaceTrace
import Test262Reflexivity

/-! Kernel controls for normalized rows. Installation and the closed
definitions are checked separately in the source certificate. -/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000

namespace JsProof.Test262.RegExpReplaceTrace.Boundary
open Objects RegExpTrace

private def localRows (ss : List String) : Option (List Command) := do
  let xs ← ss.mapM line
  loop ⟨[87,88,89,90],true,false⟩ 32 true [] (significant xs)

theorem excluded_missing_reset : localRows [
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
    r#"stopObserve();"#] = none := by kernel_rfl

theorem excluded_post_script : localRows [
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
    r#"stopObserve();"#,
    r#"stopObserve();"#] = none := by kernel_rfl

theorem excluded_stale_call : localRows [
    r#"reset();"#,
    r#"execResult = [ P(["M"], 2),null ];"#,
    r#"lastIndexResult = [ ,, ];"#,
    r#"lastIndexExpected = [ 0, ];"#,
    r#"ret = RegExp.prototype[Symbol.replace].call(myRegExp, target, "*");"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(ret, "WX*Z");"#,
    r#"assert.sameValue(log,"#,
    r#""get:flags,set:lastIndex," +"#,
    r#""get:exec,call:exec,get:result[0]," +"#,
    r#""get:exec,call:exec," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[groups],");"#,
    r#"stopObserve();"#] = none := by kernel_rfl

theorem excluded_unknown_proxy : localRows [
    r#"reset();"#,
    r#"execResult = [ P([target], 2),null ];"#,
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
    r#"stopObserve();"#] = none := by kernel_rfl

theorem excluded_lost_cleanup : localRows [
    r#"reset();"#,
    r#"execResult = [ null ];"#,
    r#"lastIndexResult = [  ];"#,
    r#"lastIndexExpected = [ 0, ];"#,
    r#"var ret = RegExp.prototype[Symbol.replace].call(myRegExp, target, "*");"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(ret, "WXYZ");"#,
    r#"assert.sameValue(log,"#,
    r#""get:flags,set:lastIndex," +"#,
    r#""get:exec,call:exec,");"#] = none := by kernel_rfl

theorem excluded_shadowed_key : localRows [
    r#"reset();"#,
    r#"execResult = [ P(["M"], 2),null ];"#,
    r#"lastIndexResult = [ ,, ];"#,
    r#"lastIndexExpected = [ 0, ];"#,
    r#"var ret = RegExp.prototype[Symbol.replace].call(myRegExp, global, "*");"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(ret, "WX*Z");"#,
    r#"assert.sameValue(log,"#,
    r#""get:flags,set:lastIndex," +"#,
    r#""get:exec,call:exec,get:result[0]," +"#,
    r#""get:exec,call:exec," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[groups],");"#,
    r#"stopObserve();"#] = none := by kernel_rfl

theorem excluded_hidden_setter : localRows [
    r#"reset();"#,
    r#"execResult = [ P(["M"], 2),null ];"#,
    r#"lastIndexResult = [ ,, ];"#,
    r#"lastIndexExpected = [ 0, ];"#,
    r#"var ret = RegExp.prototype[Symbol.replace].call(myRegExp, target, "*");"#,
    r#"assert.sameValue(arraySetterObserved, true);"#,
    r#"assert.sameValue(ret, "WX*Z");"#,
    r#"assert.sameValue(log,"#,
    r#""get:flags,set:lastIndex," +"#,
    r#""get:exec,call:exec,get:result[0]," +"#,
    r#""get:exec,call:exec," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[groups],");"#,
    r#"stopObserve();"#] = none := by kernel_rfl

theorem excluded_absent_rest : localRows [
    r#"reset();"#,
    r#"execResult = [ P(["", "d", "y"], 1, "DY"), null ];"#,
    r#"lastIndexResult = [ ,1, ];"#,
    r#"lastIndexExpected = [ 0,2, ];"#,
    r#"function replaceFunc(args) {"#,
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
    r#"stopObserve();"#] = none := by kernel_rfl

theorem excluded_different_argument : localRows [
    r#"reset();"#,
    r#"execResult = [ P(["", "d", "y"], 1, "DY"), null ];"#,
    r#"lastIndexResult = [ ,1, ];"#,
    r#"lastIndexExpected = [ 0,2, ];"#,
    r#"function replaceFunc(...args) {"#,
    r#"log += "call:replaceFunc,";"#,
    r#"assert.sameValue(args.length, 5);"#,
    r#"assert.sameValue(args[0], "DY");"#,
    r#"assert.sameValue(args[2], "d");"#,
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
    r#"stopObserve();"#] = none := by kernel_rfl

theorem excluded_nonliteral_return : localRows [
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
    r#"return target;"#,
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
    r#"stopObserve();"#] = none := by kernel_rfl

theorem excluded_getter_escape : localRows [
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
    r#"assert.sameValue(args[4], this.target);"#,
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
    r#"stopObserve();"#] = none := by kernel_rfl

theorem excluded_alternate_key : localRows [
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
    r#"var ret = RegExp.prototype[Symbol.split].call(myRegExp, target, replaceFunc);"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(ret, "W*Z");"#,
    r#"assert.sameValue(log,"#,
    r#""get:flags,set:lastIndex," +"#,
    r#""get:exec,call:exec,get:result[0],get:lastIndex,set:lastIndex," +"#,
    r#""get:exec,call:exec," +"#,
    r#""get:result[length],get:result[0],get:result[index],get:result[1],get:result[2],get:result[groups]," +"#,
    r#""call:replaceFunc,");"#,
    r#"stopObserve();"#] = none := by kernel_rfl

theorem declarations_are_unique :
    replacementSite false false [.fixed definition] = none := by kernel_rfl

theorem getter_order :
    takeFixed (loggedGetter "global")
      [.fixed "get global() {",.fixed "return false;",.fixed "},"] = none := by kernel_rfl

theorem flags_combine : flags true true = [103,117] := by kernel_rfl

theorem body_observations : observedKeys =
    [Assign.lengthKey,Assign.indexKey 0,Assign.indexKey 1,Assign.indexKey 2,
     Assign.indexKey 3,Assign.indexKey 4] := by kernel_rfl

#print axioms JsProof.Test262.RegExpReplaceTrace.Boundary.excluded_missing_reset
#print axioms JsProof.Test262.RegExpReplaceTrace.Boundary.excluded_post_script
#print axioms JsProof.Test262.RegExpReplaceTrace.Boundary.excluded_stale_call
#print axioms JsProof.Test262.RegExpReplaceTrace.Boundary.excluded_unknown_proxy
#print axioms JsProof.Test262.RegExpReplaceTrace.Boundary.excluded_lost_cleanup
#print axioms JsProof.Test262.RegExpReplaceTrace.Boundary.excluded_shadowed_key
#print axioms JsProof.Test262.RegExpReplaceTrace.Boundary.excluded_hidden_setter
#print axioms JsProof.Test262.RegExpReplaceTrace.Boundary.excluded_absent_rest
#print axioms JsProof.Test262.RegExpReplaceTrace.Boundary.excluded_different_argument
#print axioms JsProof.Test262.RegExpReplaceTrace.Boundary.excluded_nonliteral_return
#print axioms JsProof.Test262.RegExpReplaceTrace.Boundary.excluded_getter_escape
#print axioms JsProof.Test262.RegExpReplaceTrace.Boundary.excluded_alternate_key
#print axioms JsProof.Test262.RegExpReplaceTrace.Boundary.declarations_are_unique
#print axioms JsProof.Test262.RegExpReplaceTrace.Boundary.getter_order
#print axioms JsProof.Test262.RegExpReplaceTrace.Boundary.flags_combine
#print axioms JsProof.Test262.RegExpReplaceTrace.Boundary.body_observations

end JsProof.Test262.RegExpReplaceTrace.Boundary
