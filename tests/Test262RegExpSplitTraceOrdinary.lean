import Test262RegExpSplitTrace
import Test262Reflexivity

/-! Kernel controls for normalized rows. Installation and the closed
definitions are checked separately in the source certificate. -/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000

namespace JsProof.Test262.RegExpSplitTrace.Ordinary

private def localRows (ss : List String) : Option (List Command) := do
  let xs ← ss.mapM line
  loop ⟨[83,75],[121],[121]⟩ 32 [] (significant xs)

private def checked (ss : List String) := (localRows ss).map all

theorem captured : checked [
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
    r#"stopObserve();"#] = some true := by kernel_rfl

theorem empty_match : checked [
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
    r#""get:exec,call:exec,");"#,
    r#"stopObserve();"#] = some true := by kernel_rfl

theorem all_missed : checked [
    r#"reset();"#,
    r#"target = "pQ";"#,
    r#"execResult = [ null, null ];"#,
    r#"lastIndexResult = [ ,, ];"#,
    r#"lastIndexExpected = [ 0,1, ];"#,
    r#"var ret = RegExp.prototype[Symbol.split].call(myRegExp, target);"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(JSON.stringify(ret), `["pQ"]`);"#,
    r#"assert.sameValue(log,"#,
    r#""get:constructor,get:species,get:flags,call:constructor," +"#,
    r#""set:lastIndex,get:exec,call:exec,set:lastIndex,get:exec,call:exec,");"#,
    r#"stopObserve();"#] = some true := by kernel_rfl

theorem unpaired : checked [
    r#"reset();"#,
    r#"target = "Q\ud802";"#,
    r#"execResult = [ null, null ];"#,
    r#"lastIndexResult = [ ,, ];"#,
    r#"lastIndexExpected = [ 0,1 ];"#,
    r#"var ret = RegExp.prototype[Symbol.split].call(myRegExp, target);"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(JSON.stringify(ret), `["Q\\ud802"]`);"#,
    r#"assert.sameValue(log,"#,
    r#""get:constructor,get:species,get:flags,call:constructor," +"#,
    r#""set:lastIndex,get:exec,call:exec,set:lastIndex,get:exec,call:exec,");"#,
    r#"stopObserve();"#] = some true := by kernel_rfl

theorem two_proxies : checked [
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
    r#""set:lastIndex,get:exec,call:exec,set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,");"#,
    r#"stopObserve();"#] = some true := by kernel_rfl

theorem shared_alias : checked [
    r#"reset();"#,
    r#"flags = "u";"#,
    r#"expectedFlags = "uy";"#,
    r#"target = "CDEF";"#,
    r#"var E = P(["", "Z"]);"#,
    r#"execResult = [ E,E,E,E,E,E,E ];"#,
    r#"lastIndexResult = [ ,0,1,1,2,2,3,3 ];"#,
    r#"lastIndexExpected = [ 0,1,1,2,2,3,3, ];"#,
    r#"var ret = RegExp.prototype[Symbol.split].call(myRegExp, target);"#,
    r#"assert.sameValue(arraySetterObserved, false);"#,
    r#"assert.sameValue(JSON.stringify(ret), `["C","Z","D","Z","E","Z","F"]`);"#,
    r#"assert.sameValue(log,"#,
    r#""get:constructor,get:species,get:flags,call:constructor," +"#,
    r#""set:lastIndex,get:exec,call:exec,get:lastIndex,set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,get:lastIndex,set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,get:lastIndex,set:lastIndex,get:exec,call:exec,get:lastIndex,get:result[length],get:result[1],set:lastIndex,get:exec,call:exec,get:lastIndex,");"#,
    r#"stopObserve();"#] = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitTrace.Ordinary.captured
#print axioms JsProof.Test262.RegExpSplitTrace.Ordinary.empty_match
#print axioms JsProof.Test262.RegExpSplitTrace.Ordinary.all_missed
#print axioms JsProof.Test262.RegExpSplitTrace.Ordinary.unpaired
#print axioms JsProof.Test262.RegExpSplitTrace.Ordinary.two_proxies
#print axioms JsProof.Test262.RegExpSplitTrace.Ordinary.shared_alias

end JsProof.Test262.RegExpSplitTrace.Ordinary
