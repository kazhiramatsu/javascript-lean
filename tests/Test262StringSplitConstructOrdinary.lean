import Test262StringSplitConstruct
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitConstruct.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringSplitConstruct.lexAll s | none
  let c ← StringSplitConstruct.parse ts
  return StringSplitConstruct.check c

theorem discard : checked r#"function Pieces(v){this.toString=function(){return v+'-n';}; this.valueOf=function(){throw new Test262Error();};} Pieces.prototype.split=String.prototype.split; let obj=new Pieces(void 1); assert.compareArray(obj.split('-'),["undefined","n"]);"# = some true := by kernel_rfl
theorem characters : checked r#"function Pieces(v){this.toString=function(){return v+'';}; this.valueOf=function(){throw new Test262Error();};} Pieces.prototype.split=String.prototype.split; let obj=new Pieces(true); assert.compareArray(obj.split(''),["t","r","u","e"]);"# = some true := by kernel_rfl
theorem empty : checked r#"function Pieces(v){this.toString=function(){return v+'';}; this.valueOf=function(){throw new Test262Error();};} Pieces.prototype.split=String.prototype.split; let obj=new Pieces(''); assert.compareArray(obj.split(''),[]);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringSplitConstruct.Ordinary.discard
#print axioms JsProof.Test262.StringSplitConstruct.Ordinary.characters
#print axioms JsProof.Test262.StringSplitConstruct.Ordinary.empty

end JsProof.Test262.StringSplitConstruct.Ordinary
