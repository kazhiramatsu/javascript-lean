import Test262StringSplitConstruct
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitConstruct.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringSplitConstruct.lexAll s | return false
  return (StringSplitConstruct.parse ts).isSome

theorem excluded_reference : admitted r#"function Pieces(v){this.toString=function(){return obj+'-n';}; this.valueOf=function(){throw new Test262Error();};} Pieces.prototype.split=String.prototype.split; let obj=new Pieces(void 1); assert.compareArray(obj.split('-'),["undefined","n"]);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function Pieces(arguments){this.toString=function(){return v+'-n';}; this.valueOf=function(){throw new Test262Error();};} Pieces.prototype.split=String.prototype.split; let obj=new Pieces(void 1); assert.compareArray(obj.split('-'),["undefined","n"]);"# = false := by kernel_rfl
theorem excluded_method : admitted r#"function Pieces(v){this.toString=function(){return v+'';}; this.valueOf=function(){throw new Test262Error();};} Pieces.split=String.prototype.split; let obj=new Pieces(true); assert.compareArray(obj.split(''),["t","r","u","e"]);"# = false := by kernel_rfl
theorem excluded_use : admitted r#"function Pieces(v){this.toString=function(){return v+'-n';}; this.valueOf=function(){throw new Test262Error();};} Pieces.prototype.split=String.prototype.split; let obj=new Pieces(void 1); assert.compareArray(other.split('-'),["undefined","n"]);"# = false := by kernel_rfl
theorem excluded_mutation : admitted r#"function Pieces(v){this.toString=function(){v++;return v+'-n';}; this.valueOf=function(){throw new Test262Error();};} Pieces.prototype.split=String.prototype.split; let obj=new Pieces(void 1); assert.compareArray(obj.split('-'),["undefined","n"]);"# = false := by kernel_rfl
theorem excluded_setter : admitted r#"function Pieces(v){this.toString=function(){return v+'-n';}; this.toString=function(){throw new Test262Error();};} Pieces.prototype.split=String.prototype.split; let obj=new Pieces(void 1); assert.compareArray(obj.split('-'),["undefined","n"]);"# = false := by kernel_rfl
theorem excluded_throw_break : admitted r#"function Pieces(v){this.toString=function(){return v+'-n';}; this.valueOf=function(){throw
new Test262Error();};} Pieces.prototype.split=String.prototype.split; let obj=new Pieces(void 1); assert.compareArray(obj.split('-'),["undefined","n"]);"# = false := by kernel_rfl
theorem excluded_hole : admitted r#"function Pieces(v){this.toString=function(){return v+'';}; this.valueOf=function(){throw new Test262Error();};} Pieces.prototype.split=String.prototype.split; let obj=new Pieces(true); assert.compareArray(obj.split(''),[,"t","r","u","e"]);"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"function Pieces(v){this.toString=function(){return v+'-n';}; this.valueOf=function(){throw new Test262Error();};} Pieces.prototype.split=String.prototype.split; let obj=new Pieces(void 1); assert.compareArray(obj.split('-'),["undefined","n"]); leak();"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringSplitConstruct.Boundary.excluded_reference
#print axioms JsProof.Test262.StringSplitConstruct.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringSplitConstruct.Boundary.excluded_method
#print axioms JsProof.Test262.StringSplitConstruct.Boundary.excluded_use
#print axioms JsProof.Test262.StringSplitConstruct.Boundary.excluded_mutation
#print axioms JsProof.Test262.StringSplitConstruct.Boundary.excluded_setter
#print axioms JsProof.Test262.StringSplitConstruct.Boundary.excluded_throw_break
#print axioms JsProof.Test262.StringSplitConstruct.Boundary.excluded_hole
#print axioms JsProof.Test262.StringSplitConstruct.Boundary.excluded_trailing

end JsProof.Test262.StringSplitConstruct.Boundary
