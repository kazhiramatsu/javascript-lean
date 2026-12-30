import Test262RegExpDuckSearch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpDuckSearch.Ordinary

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

theorem signed_zero : checked r#"var re=new RegExp(/t/y);re.lastIndex=-0;re[Symbol.search]('t');assert.sameValue(re.lastIndex,-0);"# = some true := by kernel_rfl
theorem miss : checked r#"var re=new RegExp(/u/g);re.lastIndex=6;re[Symbol.search]('q');assert.sameValue(re.lastIndex,6);"# = some true := by kernel_rfl
theorem negative : checked r#"var re=new RegExp(/m/);re.lastIndex=-2;re[Symbol.search]('m');assert.sameValue(re.lastIndex,-2);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpDuckSearch.Ordinary.signed_zero
#print axioms JsProof.Test262.RegExpDuckSearch.Ordinary.miss
#print axioms JsProof.Test262.RegExpDuckSearch.Ordinary.negative

end JsProof.Test262.RegExpDuckSearch.Ordinary
