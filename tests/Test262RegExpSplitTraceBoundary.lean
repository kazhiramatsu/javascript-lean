import Test262RegExpSplitTrace
import Test262Reflexivity

/-! Kernel controls for normalized rows. Installation and the closed
definitions are checked separately in the source certificate. -/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000

namespace JsProof.Test262.RegExpSplitTrace.Boundary
open Objects RegExpTrace

private def localRows (ss : List String) : Option (List Command) := do
  let xs ← ss.mapM line
  loop ⟨[83,75],[121],[121]⟩ 32 [] (significant xs)

theorem excluded_missing_reset : localRows [
    r#"execResult = [ P(["Q", "r"]), null ];"#,
    r#"lastIndexResult = [ ,1, ];"#,
    r#"lastIndexExpected = [ 0,1, ];"#,
    r#"var ret = RegExp.prototype[Symbol.split].call(myRegExp, target);"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(JSON.stringify(ret), `["","r","K"]`);"#,
    r#"assert.sameValue(log,"#,
    r#""get:constructor,get:species,get:flags,call:constructor," +"#,
    r#""set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,");"#,
    r#"stopObserve();"#] = none := by kernel_rfl

theorem excluded_post_script : localRows [
    r#"reset();"#,
    r#"execResult = [ P(["Q", "r"]), null ];"#,
    r#"lastIndexResult = [ ,1, ];"#,
    r#"lastIndexExpected = [ 0,1, ];"#,
    r#"var ret = RegExp.prototype[Symbol.split].call(myRegExp, target);"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(JSON.stringify(ret), `["","r","K"]`);"#,
    r#"assert.sameValue(log,"#,
    r#""get:constructor,get:species,get:flags,call:constructor," +"#,
    r#""set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,");"#,
    r#"stopObserve();"#,
    r#"stopObserve();"#] = none := by kernel_rfl

theorem excluded_stale_call : localRows [
    r#"reset();"#,
    r#"execResult = [ P(["Q", "r"]), null ];"#,
    r#"lastIndexResult = [ ,1, ];"#,
    r#"lastIndexExpected = [ 0,1, ];"#,
    r#"ret = RegExp.prototype[Symbol.split].call(myRegExp, target);"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(JSON.stringify(ret), `["","r","K"]`);"#,
    r#"assert.sameValue(log,"#,
    r#""get:constructor,get:species,get:flags,call:constructor," +"#,
    r#""set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,");"#,
    r#"stopObserve();"#] = none := by kernel_rfl

theorem excluded_nonliteral : localRows [
    r#"reset();"#,
    r#"execResult = [ P([target, "r"]), null ];"#,
    r#"lastIndexResult = [ ,1, ];"#,
    r#"lastIndexExpected = [ 0,1, ];"#,
    r#"var ret = RegExp.prototype[Symbol.split].call(myRegExp, target);"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(JSON.stringify(ret), `["","r","K"]`);"#,
    r#"assert.sameValue(log,"#,
    r#""get:constructor,get:species,get:flags,call:constructor," +"#,
    r#""set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,");"#,
    r#"stopObserve();"#] = none := by kernel_rfl

theorem excluded_lost_cleanup : localRows [
    r#"reset();"#,
    r#"target = "";"#,
    r#"execResult = [ P(["z"]) ];"#,
    r#"lastIndexResult = [  ];"#,
    r#"lastIndexExpected = [  ];"#,
    r#"var ret = RegExp.prototype[Symbol.split].call(myRegExp, target);"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(JSON.stringify(ret), `[]`);"#,
    r#"assert.sameValue(log,"#,
    r#""get:constructor,get:species,get:flags,call:constructor," +"#,
    r#""get:exec,call:exec,");"#] = none := by kernel_rfl

theorem excluded_shadowed_key : localRows [
    r#"reset();"#,
    r#"execResult = [ P(["Q", "r"]), null ];"#,
    r#"lastIndexResult = [ ,1, ];"#,
    r#"lastIndexExpected = [ 0,1, ];"#,
    r#"var ret = RegExp.prototype[Symbol.split].call(myRegExp, flags);"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(JSON.stringify(ret), `["","r","K"]`);"#,
    r#"assert.sameValue(log,"#,
    r#""get:constructor,get:species,get:flags,call:constructor," +"#,
    r#""set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,");"#,
    r#"stopObserve();"#] = none := by kernel_rfl

theorem excluded_computed : localRows [
    r#"reset();"#,
    r#"execResult = [ P(["Q", "r"]), null ];"#,
    r#"lastIndexResult = [ ,1, ];"#,
    r#"lastIndexExpected = [ 0,1, ];"#,
    r#"var ret = RegExp.prototype[Symbol.split].call(myRegExp, target);"#,
    r#"assert.sameValue(arraySetterObserved, true);"#,
    r#"assert.sameValue(JSON.stringify(ret), `["","r","K"]`);"#,
    r#"assert.sameValue(log,"#,
    r#""get:constructor,get:species,get:flags,call:constructor," +"#,
    r#""set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,");"#,
    r#"stopObserve();"#] = none := by kernel_rfl

theorem excluded_interpolated : localRows [
    r#"reset();"#,
    r#"execResult = [ P(["Q", "r"]), null ];"#,
    r#"lastIndexResult = [ ,1, ];"#,
    r#"lastIndexExpected = [ 0,1, ];"#,
    r#"var ret = RegExp.prototype[Symbol.split].call(myRegExp, target);"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(JSON.stringify(ret), `["","r","${target}"]`);"#,
    r#"assert.sameValue(log,"#,
    r#""get:constructor,get:species,get:flags,call:constructor," +"#,
    r#""set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,");"#,
    r#"stopObserve();"#] = none := by kernel_rfl

theorem excluded_eval_part : localRows [
    r#"reset();"#,
    r#"execResult = [ P(["Q", "r"]), null ];"#,
    r#"lastIndexResult = [ ,1, ];"#,
    r#"lastIndexExpected = [ 0,1, ];"#,
    r#"var ret = RegExp.prototype[Symbol.split].call(myRegExp, target);"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(JSON.stringify(ret), `["","r","K"]`);"#,
    r#"assert.sameValue(log,"#,
    r#"(call(), "get:constructor,get:species,get:flags,call:constructor," +"#,
    r#""set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,");"#,
    r#"stopObserve();"#] = none := by kernel_rfl

theorem excluded_legacy_octal : localRows [
    r#"reset();"#,
    r#"flags = "u";"#,
    r#"expectedFlags = "uy";"#,
    r#"target = "CDEF";"#,
    r#"var E = P(["", "Z"]);"#,
    r#"execResult = [ E,E,E,E,E,E,E ];"#,
    r#"lastIndexResult = [ ,00,1,1,2,2,3,3 ];"#,
    r#"lastIndexExpected = [ 0,1,1,2,2,3,3, ];"#,
    r#"var ret = RegExp.prototype[Symbol.split].call(myRegExp, target);"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(JSON.stringify(ret), `["C","Z","D","Z","E","Z","F"]`);"#,
    r#"assert.sameValue(log,"#,
    r#""get:constructor,get:species,get:flags,call:constructor," +"#,
    r#""set:lastIndex,get:exec,call:exec,get:lastIndex,set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,get:lastIndex,set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,get:lastIndex,set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,get:lastIndex,");"#,
    r#"stopObserve();"#] = none := by kernel_rfl

private def trial : World :=
  ⟨[{},monitored,{prototype := some arrayProto}],{flags := []}⟩

theorem setter_active :
    Objects.set setter trial 2 (Assign.indexKey 7) (num 1) (.object 2) 4 =
      some (.normal true,{trial with extra.hit := true}) := by kernel_rfl

theorem inherited_hole :
    readPlain trial 2 (Assign.indexKey 7) = (.normal .undef,trial) := by kernel_rfl

theorem builtin_replaced :
    takeFixed ["return execResult[n++];"] [.fixed "return execResult[++n];"] =
      none := by kernel_rfl

theorem wrong_constructor :
    takeFixed [same "pattern" "myRegExp"] [.fixed "assert.sameValue(pattern, this);"] =
      none := by kernel_rfl

theorem shared_identity :
    replies (some (.object 89)) trial [.alias,.alias] =
      some ([.object 89,.object 89],trial) := by kernel_rfl

theorem missing_shared :
    replies none trial [.alias] = none := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitTrace.Boundary.excluded_missing_reset
#print axioms JsProof.Test262.RegExpSplitTrace.Boundary.excluded_post_script
#print axioms JsProof.Test262.RegExpSplitTrace.Boundary.excluded_stale_call
#print axioms JsProof.Test262.RegExpSplitTrace.Boundary.excluded_nonliteral
#print axioms JsProof.Test262.RegExpSplitTrace.Boundary.excluded_lost_cleanup
#print axioms JsProof.Test262.RegExpSplitTrace.Boundary.excluded_shadowed_key
#print axioms JsProof.Test262.RegExpSplitTrace.Boundary.excluded_computed
#print axioms JsProof.Test262.RegExpSplitTrace.Boundary.excluded_interpolated
#print axioms JsProof.Test262.RegExpSplitTrace.Boundary.excluded_eval_part
#print axioms JsProof.Test262.RegExpSplitTrace.Boundary.excluded_legacy_octal
#print axioms JsProof.Test262.RegExpSplitTrace.Boundary.setter_active
#print axioms JsProof.Test262.RegExpSplitTrace.Boundary.inherited_hole
#print axioms JsProof.Test262.RegExpSplitTrace.Boundary.builtin_replaced
#print axioms JsProof.Test262.RegExpSplitTrace.Boundary.wrong_constructor
#print axioms JsProof.Test262.RegExpSplitTrace.Boundary.shared_identity
#print axioms JsProof.Test262.RegExpSplitTrace.Boundary.missing_shared

end JsProof.Test262.RegExpSplitTrace.Boundary
