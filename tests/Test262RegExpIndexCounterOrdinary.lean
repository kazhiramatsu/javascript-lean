import Test262RegExpIndexCounter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpIndexCounter.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpIndexCounter.lexAll s | none
  let c ← RegExpIndexCounter.parse ts
  return RegExpIndexCounter.check c

theorem hooks : checked r#"var a=/./,n=2;a.lastIndex={toString:function(){n--;},valueOf:function(){n++;return 4;}};a.exec("");a.lastIndex={toString:function(){n++;return '0';}};a.exec("x");a.lastIndex={valueOf:function(){n++;return 4;}};a.exec("kz");assert.sameValue(n,5,"counter "+n);"# = some true := by kernel_rfl
theorem ignored : checked r#"var a=/x/,n=2;a.lastIndex={valueOf:function(){n++;},toString:function(){n--;}};a.exec("");assert.sameValue(n,3);"# = some true := by kernel_rfl
theorem decreased : checked r#"var a=/./,n=2;a.lastIndex={toString:function(){n--;}};a.exec("");assert.sameValue(n,1,"counter "+n);"# = some true := by kernel_rfl
theorem preferred : checked r#"var a=/k/,n=2;a.lastIndex={toString:function(){n++;return '0';},valueOf:function(){n--;return 1;}};a.exec("");assert.sameValue(n,1,"first");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpIndexCounter.Ordinary.hooks
#print axioms JsProof.Test262.RegExpIndexCounter.Ordinary.ignored
#print axioms JsProof.Test262.RegExpIndexCounter.Ordinary.decreased
#print axioms JsProof.Test262.RegExpIndexCounter.Ordinary.preferred

end JsProof.Test262.RegExpIndexCounter.Ordinary
