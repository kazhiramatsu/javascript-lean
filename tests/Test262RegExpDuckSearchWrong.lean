import Test262RegExpDuckSearch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpDuckSearch.Wrong

private def checked (s : String) : Option Bool := do
  let .word "var" :: .word "re" :: .gt :: .word "new" :: .word "RegExp" ::
      .lp :: .word literal :: .rp :: .semi :: .word "re" :: .dot :: .word "lastIndex" ::
      .gt :: rest ← RegExpDuck.lex s | none
  let p ← RegExpModifier.spelling literal
  let (cur,.semi :: .word "re" :: .lb :: .word "Symbol" :: .dot :: .word "search" ::
    .rb :: .lp :: .text input :: .rp :: .semi :: .word "assert" :: .dot :: .word "sameValue" ::
    .lp :: .word "re" :: .dot :: .word "lastIndex" :: .comma :: tail) ←
    RegExpExecMatrix.signed rest | none
  let (expected,[.rp,.semi]) ← RegExpExecMatrix.signed tail | none
  let row : Row := ⟨⟨p,false⟩,cur,input⟩
  let x ← RegExpDuck.construct false false row.request
  let (_,h) ← prepare row x .basic
  let t ← invoke x h input false
  return (observe x (.primitive (.number expected.value))).check t

theorem positive_zero : checked r#"var re=new RegExp(/t/y);re.lastIndex=-0;re[Symbol.search]('t');assert.sameValue(re.lastIndex,0);"# = some false := by kernel_rfl
theorem reset_miss : checked r#"var re=new RegExp(/r/g);re.lastIndex=3;re[Symbol.search]('z');assert.sameValue(re.lastIndex,0);"# = some false := by kernel_rfl
theorem end_pos : checked r#"var re=new RegExp(/q/y);re.lastIndex=0;re[Symbol.search]('q');assert.sameValue(re.lastIndex,1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpDuckSearch.Wrong.positive_zero
#print axioms JsProof.Test262.RegExpDuckSearch.Wrong.reset_miss
#print axioms JsProof.Test262.RegExpDuckSearch.Wrong.end_pos

end JsProof.Test262.RegExpDuckSearch.Wrong
