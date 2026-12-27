import Test262Join
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JoinScripts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem empty : checked r#"assert.sameValue([].join(),'');"# = some true := by kernel_rfl

theorem emptyWrong : checked r#"assert.sameValue([].join(),',');"# = some false := by kernel_rfl

theorem holes : checked r#"assert.sameValue([,,].join(':'),':');"# = some true := by kernel_rfl

theorem holesWrong : checked r#"assert.sameValue([,,].join(':'),'');"# = some false := by kernel_rfl

theorem nullish : checked r#"assert.sameValue([null,undefined,,1,null].join('|'),'|||1|');"# = some true := by kernel_rfl

theorem nullishWrong : checked r#"assert.sameValue([null,undefined,,1,null].join('|'),'null||1|');"# = some false := by kernel_rfl

theorem unsetSeparator : checked r#"assert.sameValue([1,2,3].join(undefined),'1,2,3');"# = some true := by kernel_rfl

theorem unsetSeparatorWrong : checked r#"assert.sameValue([1,2,3].join(undefined),'1undefined2undefined3');"# = some false := by kernel_rfl

theorem emptySeparator : checked r#"assert.sameValue([1,2,3].join(''),'123');"# = some true := by kernel_rfl

theorem emptySeparatorWrong : checked r#"assert.sameValue([1,2,3].join(''),'1,2,3');"# = some false := by kernel_rfl

theorem nullSeparator : checked r#"assert.sameValue([1,2].join(null),'1null2');"# = some true := by kernel_rfl

theorem nullSeparatorWrong : checked r#"assert.sameValue([1,2].join(null),'12');"# = some false := by kernel_rfl

theorem primitiveSeparator : checked r#"assert.sameValue([1,2].join(false),'1false2');"# = some true := by kernel_rfl

theorem primitiveSeparatorWrong : checked r#"assert.sameValue([1,2].join(false),'12');"# = some false := by kernel_rfl

theorem specialNumbers : checked r#"assert.sameValue([NaN,Infinity,-Infinity,-0].join(),'NaN,Infinity,-Infinity,0');"# = some true := by kernel_rfl

theorem specialNumbersWrong : checked r#"assert.sameValue([NaN,Infinity,-Infinity,-0].join(),'NaN,Infinity,-Infinity,-0');"# = some false := by kernel_rfl

theorem radixTen : checked r#"assert.sameValue([12n,-15n,0n].join(),'12,-15,0');"# = some true := by kernel_rfl

theorem radixTenWrong : checked r#"assert.sameValue([12n,-15n,0n].join(),'12n,-15n,0n');"# = some false := by kernel_rfl

theorem decimalForms : checked r#"assert.sameValue([0.5,0.001,1.25].join(),'0.5,0.001,1.25');"# = some true := by kernel_rfl

theorem decimalFormsWrong : checked r#"assert.sameValue([0.5,0.001,1.25].join(),'0.50,0.001,1.25');"# = some false := by kernel_rfl

theorem extreme : checked r#"assert.sameValue([Number.MIN_VALUE,Number.MAX_VALUE].join('/'),'5e-324/1.7976931348623157e+308');"# = some true := by kernel_rfl

theorem extremeWrong : checked r#"assert.sameValue([Number.MIN_VALUE,Number.MAX_VALUE].join('/'),'0/Infinity');"# = some false := by kernel_rfl

theorem rounding : checked r#"assert.sameValue([9007199254740993,-0.0].join('/'),'9007199254740992/0');"# = some true := by kernel_rfl

theorem roundingWrong : checked r#"assert.sameValue([9007199254740993,-0.0].join('/'),'9007199254740993/0');"# = some false := by kernel_rfl

theorem longPower : checked r#"assert.sameValue([1.0].join(),'1');"# = some true := by kernel_rfl

theorem longPowerWrong : checked r#"assert.sameValue([1.0].join(),'1.0');"# = some false := by kernel_rfl

theorem surrogates : checked r#"assert.sameValue(['\uD83D','\uDE00'].join(''),'\u{1F600}');"# = some true := by kernel_rfl

theorem surrogatesWrong : checked r#"assert.sameValue(['\uD83D','\uDE00'].join(''),'\uDE00\uD83D');"# = some false := by kernel_rfl

theorem loneUnit : checked r#"assert.sameValue(['\uD800','x'].join('\x2f'),'\uD800/x');"# = some true := by kernel_rfl

theorem loneUnitWrong : checked r#"assert.sameValue(['\uD800','x'].join('\x2f'),'x');"# = some false := by kernel_rfl

theorem borrowRecord : checked r#"assert.sameValue(Array.prototype.join.call({length:' 2 ',0:'n',1:5}),'n,5');"# = some true := by kernel_rfl

theorem borrowRecordWrong : checked r#"assert.sameValue(Array.prototype.join.call({length:' 2 ',0:'n',1:5}),'');"# = some false := by kernel_rfl

theorem borrowWrapper : checked r#"assert.sameValue(Array.prototype.join.call('ab','+'),'a+b');"# = some true := by kernel_rfl

theorem borrowWrapperWrong : checked r#"assert.sameValue(Array.prototype.join.call('ab','+'),'ab');"# = some false := by kernel_rfl

theorem borrowUTF16 : checked r#"assert.sameValue(Array.prototype.join.call('\uD83D\uDE00','-'),'\uD83D-\uDE00');"# = some true := by kernel_rfl

theorem borrowUTF16Wrong : checked r#"assert.sameValue(Array.prototype.join.call('\uD83D\uDE00','-'),'\u{1F600}');"# = some false := by kernel_rfl

theorem emptyBool : checked r#"assert.sameValue(Array.prototype.join.call(false),'');"# = some true := by kernel_rfl

theorem emptyBoolWrong : checked r#"assert.sameValue(Array.prototype.join.call(false),'false');"# = some false := by kernel_rfl

theorem inherited : checked r#"Array.prototype[1]=5;assert.sameValue([1,,3].join('/'),'1/5/3');"# = some true := by kernel_rfl

theorem inheritedWrong : checked r#"Array.prototype[1]=5;assert.sameValue([1,,3].join('/'),'1//3');"# = some false := by kernel_rfl

theorem borrowed : checked r#"var obj={length:2,1:'v'};obj.join=Array.prototype.join;assert.sameValue(obj.join(':'),':v');"# = some true := by kernel_rfl

theorem borrowedWrong : checked r#"var obj={length:2,1:'v'};obj.join=Array.prototype.join;assert.sameValue(obj.join(':'),'v');"# = some false := by kernel_rfl

theorem nested : checked r#"var x=[1,2];assert.sameValue([x,x].join('|'),'1,2|1,2');"# = some true := by kernel_rfl

theorem nestedWrong : checked r#"var x=[1,2];assert.sameValue([x,x].join('|'),'1|2|1|2');"# = some false := by kernel_rfl

theorem nestedOverride : checked r#"var x=[1,2];x.join=null;assert.sameValue([x].join(),'[object Array]');"# = some true := by kernel_rfl

theorem nestedOverrideWrong : checked r#"var x=[1,2];x.join=null;assert.sameValue([x].join(),'1,2');"# = some false := by kernel_rfl

end JsProof.Test262.JoinScripts.Controls

#print axioms JsProof.Test262.JoinScripts.Controls.empty
#print axioms JsProof.Test262.JoinScripts.Controls.emptyWrong
#print axioms JsProof.Test262.JoinScripts.Controls.holes
#print axioms JsProof.Test262.JoinScripts.Controls.holesWrong
#print axioms JsProof.Test262.JoinScripts.Controls.nullish
#print axioms JsProof.Test262.JoinScripts.Controls.nullishWrong
#print axioms JsProof.Test262.JoinScripts.Controls.unsetSeparator
#print axioms JsProof.Test262.JoinScripts.Controls.unsetSeparatorWrong
#print axioms JsProof.Test262.JoinScripts.Controls.emptySeparator
#print axioms JsProof.Test262.JoinScripts.Controls.emptySeparatorWrong
#print axioms JsProof.Test262.JoinScripts.Controls.nullSeparator
#print axioms JsProof.Test262.JoinScripts.Controls.nullSeparatorWrong
#print axioms JsProof.Test262.JoinScripts.Controls.primitiveSeparator
#print axioms JsProof.Test262.JoinScripts.Controls.primitiveSeparatorWrong
#print axioms JsProof.Test262.JoinScripts.Controls.specialNumbers
#print axioms JsProof.Test262.JoinScripts.Controls.specialNumbersWrong
#print axioms JsProof.Test262.JoinScripts.Controls.radixTen
#print axioms JsProof.Test262.JoinScripts.Controls.radixTenWrong
#print axioms JsProof.Test262.JoinScripts.Controls.decimalForms
#print axioms JsProof.Test262.JoinScripts.Controls.decimalFormsWrong
#print axioms JsProof.Test262.JoinScripts.Controls.extreme
#print axioms JsProof.Test262.JoinScripts.Controls.extremeWrong
#print axioms JsProof.Test262.JoinScripts.Controls.rounding
#print axioms JsProof.Test262.JoinScripts.Controls.roundingWrong
#print axioms JsProof.Test262.JoinScripts.Controls.longPower
#print axioms JsProof.Test262.JoinScripts.Controls.longPowerWrong
#print axioms JsProof.Test262.JoinScripts.Controls.surrogates
#print axioms JsProof.Test262.JoinScripts.Controls.surrogatesWrong
#print axioms JsProof.Test262.JoinScripts.Controls.loneUnit
#print axioms JsProof.Test262.JoinScripts.Controls.loneUnitWrong
#print axioms JsProof.Test262.JoinScripts.Controls.borrowRecord
#print axioms JsProof.Test262.JoinScripts.Controls.borrowRecordWrong
#print axioms JsProof.Test262.JoinScripts.Controls.borrowWrapper
#print axioms JsProof.Test262.JoinScripts.Controls.borrowWrapperWrong
#print axioms JsProof.Test262.JoinScripts.Controls.borrowUTF16
#print axioms JsProof.Test262.JoinScripts.Controls.borrowUTF16Wrong
#print axioms JsProof.Test262.JoinScripts.Controls.emptyBool
#print axioms JsProof.Test262.JoinScripts.Controls.emptyBoolWrong
#print axioms JsProof.Test262.JoinScripts.Controls.inherited
#print axioms JsProof.Test262.JoinScripts.Controls.inheritedWrong
#print axioms JsProof.Test262.JoinScripts.Controls.borrowed
#print axioms JsProof.Test262.JoinScripts.Controls.borrowedWrong
#print axioms JsProof.Test262.JoinScripts.Controls.nested
#print axioms JsProof.Test262.JoinScripts.Controls.nestedWrong
#print axioms JsProof.Test262.JoinScripts.Controls.nestedOverride
#print axioms JsProof.Test262.JoinScripts.Controls.nestedOverrideWrong
