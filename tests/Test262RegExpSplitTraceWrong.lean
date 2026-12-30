import Test262RegExpSplitTrace
import Test262Reflexivity

/-! Kernel controls for normalized rows. Installation and the closed
definitions are checked separately in the source certificate. -/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000

namespace JsProof.Test262.RegExpSplitTrace.Wrong

private def localRows (ss : List String) : Option (List Command) := do
  let xs ← ss.mapM line
  loop ⟨[83,75],[121],[121]⟩ 32 [] (significant xs)

private def checked (ss : List String) := (localRows ss).map all

theorem bad_write : checked [
    r#"reset();"#,
    r#"execResult = [ P(["Q", "r"]), null ];"#,
    r#"lastIndexResult = [ ,1, ];"#,
    r#"lastIndexExpected = [ 1,1, ];"#,
    r#"var ret = RegExp.prototype[Symbol.split].call(myRegExp, target);"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(JSON.stringify(ret), `["","r","K"]`);"#,
    r#"assert.sameValue(log,"#,
    r#""get:constructor,get:species,get:flags,call:constructor," +"#,
    r#""set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,");"#,
    r#"stopObserve();"#] = some false := by kernel_rfl

theorem bad_target : checked [
    r#"reset();"#,
    r#"execResult = [ P(["Q", "r"]), null ];"#,
    r#"lastIndexResult = [ ,1, ];"#,
    r#"lastIndexExpected = [ 0,1, ];"#,
    r#"var ret = RegExp.prototype[Symbol.split].call(myRegExp, target);"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(JSON.stringify(ret), `["","r","S"]`);"#,
    r#"assert.sameValue(log,"#,
    r#""get:constructor,get:species,get:flags,call:constructor," +"#,
    r#""set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,");"#,
    r#"stopObserve();"#] = some false := by kernel_rfl

theorem bad_flags : checked [
    r#"reset();"#,
    r#"flags = "m";"#,
    r#"target = "";"#,
    r#"execResult = [ P(["z"]) ];"#,
    r#"lastIndexResult = [  ];"#,
    r#"lastIndexExpected = [  ];"#,
    r#"var ret = RegExp.prototype[Symbol.split].call(myRegExp, target);"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(JSON.stringify(ret), `[]`);"#,
    r#"assert.sameValue(log,"#,
    r#""get:constructor,get:species,get:flags,call:constructor," +"#,
    r#""get:exec,call:exec,");"#,
    r#"stopObserve();"#] = some false := by kernel_rfl

theorem raw_surrogate : checked [
    r#"reset();"#,
    r#"target = "Q\ud802";"#,
    r#"execResult = [ null, null ];"#,
    r#"lastIndexResult = [ ,, ];"#,
    r#"lastIndexExpected = [ 0,1 ];"#,
    r#"var ret = RegExp.prototype[Symbol.split].call(myRegExp, target);"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(JSON.stringify(ret), `["Q\ud802"]`);"#,
    r#"assert.sameValue(log,"#,
    r#""get:constructor,get:species,get:flags,call:constructor," +"#,
    r#""set:lastIndex,get:exec,call:exec,set:lastIndex,get:exec,call:exec,");"#,
    r#"stopObserve();"#] = some false := by kernel_rfl

theorem reversed_proxy : checked [
    r#"reset();"#,
    r#"target = "KDQA";"#,
    r#"execResult = [ null, P(["", "G"]),P(["","Y"]),null ];"#,
    r#"lastIndexResult = [ ,,2,3, ];"#,
    r#"lastIndexExpected = [ 0,1,2,3, ];"#,
    r#"var ret = RegExp.prototype[Symbol.split].call(myRegExp, target);"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(JSON.stringify(ret), `["K","G","","Y","A"]`);"#,
    r#"assert.sameValue(log,"#,
    r#""get:constructor,get:species,get:flags,call:constructor," +"#,
    r#""set:lastIndex,get:exec,call:exec,set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[1],get:result[length],set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,");"#,
    r#"stopObserve();"#] = some false := by kernel_rfl

theorem old_position : checked [
    r#"reset();"#,
    r#"flags = "u";"#,
    r#"expectedFlags = "uy";"#,
    r#"target = "CDEF";"#,
    r#"var E = P(["", "Z"]);"#,
    r#"execResult = [ E,E,E,E,E,E,E ];"#,
    r#"lastIndexResult = [ ,0,1,1,2,2,3,4 ];"#,
    r#"lastIndexExpected = [ 0,1,1,2,2,3,3, ];"#,
    r#"var ret = RegExp.prototype[Symbol.split].call(myRegExp, target);"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(JSON.stringify(ret), `["C","Z","D","Z","E","Z","F"]`);"#,
    r#"assert.sameValue(log,"#,
    r#""get:constructor,get:species,get:flags,call:constructor," +"#,
    r#""set:lastIndex,get:exec,call:exec,get:lastIndex,set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,get:lastIndex,set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,get:lastIndex,set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,get:lastIndex,");"#,
    r#"stopObserve();"#] = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitTrace.Wrong.bad_write
#print axioms JsProof.Test262.RegExpSplitTrace.Wrong.bad_target
#print axioms JsProof.Test262.RegExpSplitTrace.Wrong.bad_flags
#print axioms JsProof.Test262.RegExpSplitTrace.Wrong.raw_surrogate
#print axioms JsProof.Test262.RegExpSplitTrace.Wrong.reversed_proxy
#print axioms JsProof.Test262.RegExpSplitTrace.Wrong.old_position

end JsProof.Test262.RegExpSplitTrace.Wrong
