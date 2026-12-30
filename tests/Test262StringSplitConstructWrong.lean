import Test262StringSplitConstruct
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitConstruct.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringSplitConstruct.lexAll s | none
  let c ← StringSplitConstruct.parse ts
  return StringSplitConstruct.check c

theorem reversed : checked r#"function Pieces(v){this.toString=function(){return v+'';}; this.valueOf=function(){throw new Test262Error();};} Pieces.prototype.split=String.prototype.split; let obj=new Pieces(true); assert.compareArray(obj.split(''),["e","u","r","t"]);"# = some false := by kernel_rfl
theorem discard_missed : checked r#"function Pieces(v){this.toString=function(){return v+'';}; this.valueOf=function(){throw new Test262Error();};} Pieces.prototype.split=String.prototype.split; let obj=new Pieces(void 1); assert.compareArray(obj.split('n'),["1"]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringSplitConstruct.Wrong.reversed
#print axioms JsProof.Test262.StringSplitConstruct.Wrong.discard_missed

end JsProof.Test262.StringSplitConstruct.Wrong
