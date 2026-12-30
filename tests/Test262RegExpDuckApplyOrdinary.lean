import Test262RegExpDuckApply
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpDuckApply.Ordinary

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

theorem sticky : checked r#"var re=new RegExp(/t/y);re.lastIndex=-0;Reflect.apply(RegExp.prototype[Symbol.match],re,['t']);assert.sameValue(re.lastIndex,1);"# = some true := by kernel_rfl
theorem reset : checked r#"var re=new RegExp(/r/g);re.lastIndex=4;Reflect.apply(RegExp.prototype[Symbol.replace],re,['rr']);assert.sameValue(re.lastIndex,0);"# = some true := by kernel_rfl
theorem negative : checked r#"var re=new RegExp(/x/);re.lastIndex=-0;Reflect.apply(RegExp.prototype[Symbol.replace],re,['q']);assert.sameValue(re.lastIndex,-0);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpDuckApply.Ordinary.sticky
#print axioms JsProof.Test262.RegExpDuckApply.Ordinary.reset
#print axioms JsProof.Test262.RegExpDuckApply.Ordinary.negative

end JsProof.Test262.RegExpDuckApply.Ordinary
