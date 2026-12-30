import Test262RegExpDuckApply
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpDuckApply.Wrong

private def checked (s : String) : Option Bool := do
  let .word "var" :: .word "re" :: .gt :: .word "new" :: .word "RegExp" ::
      .lp :: .word literal :: .rp :: .semi :: .word "re" :: .dot :: .word "lastIndex" ::
      .gt :: rest ← RegExpDuck.lex s | none
  let p ← RegExpModifier.spelling literal
  let (cur,.semi :: .word "Reflect" :: .dot :: .word "apply" :: .lp ::
      .word "RegExp" :: .dot :: .word "prototype" :: .lb :: .word "Symbol" :: .dot ::
      .word field :: .rb :: .comma :: .word "re" :: .comma :: .lb :: .text input ::
      .rb :: .rp :: .semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word "re" :: .dot :: .word "lastIndex" :: .comma :: tail) ←
    RegExpExecMatrix.signed rest | none
  let (expected,[.rp,.semi]) ← RegExpExecMatrix.signed tail | none
  let m ← match field with
    | "match" => some Method.matching
    | "replace" => some Method.replacing
    | _ => none
  return accepts m false .basic ⟨⟨p,false⟩,cur,input,expected⟩

theorem positive_zero : checked r#"var re=new RegExp(/x/);re.lastIndex=-0;Reflect.apply(RegExp.prototype[Symbol.match],re,['x']);assert.sameValue(re.lastIndex,0);"# = some false := by kernel_rfl
theorem retained : checked r#"var re=new RegExp(/k/g);re.lastIndex=2;Reflect.apply(RegExp.prototype[Symbol.match],re,['k']);assert.sameValue(re.lastIndex,2);"# = some false := by kernel_rfl
theorem miss : checked r#"var re=new RegExp(/q/y);re.lastIndex=0;Reflect.apply(RegExp.prototype[Symbol.replace],re,['k']);assert.sameValue(re.lastIndex,1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpDuckApply.Wrong.positive_zero
#print axioms JsProof.Test262.RegExpDuckApply.Wrong.retained
#print axioms JsProof.Test262.RegExpDuckApply.Wrong.miss

end JsProof.Test262.RegExpDuckApply.Wrong
