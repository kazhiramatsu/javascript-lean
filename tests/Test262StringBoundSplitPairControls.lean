import Test262StringBoundSplitPair
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringBoundSplit.PairControls

def measured (s : String) : Option Program := do
  let .ok ts := StringBoundSplit.lexAll s | none
  StringBoundSplit.parse ts

def sample := r#"var f=String.prototype.split.bind(this); var lim={valueOf:function(){return 1;}}; try{toString=Object.prototype.toString;}catch(err){;} if(toString===Object.prototype.toString){var label=toString(); var a=f(eval('"b"'),lim); assert.sameValue(typeof a,'object'); assert.sameValue(a.constructor,Array); assert.sameValue(a.length,1); assert.sameValue(a[0].substring(2,0),'[o');}"#

def command : Program :=
  ⟨⟨"f","lim","label","a"⟩,Objects.Tagging.ascii "\"b\"",1,
   ⟨Objects.Tagging.ascii "object",1,0,2,0,Objects.Tagging.ascii "[o"⟩⟩

theorem binding : measured sample = some command := by kernel_rfl
theorem all_cells : (branch true command [Objects.Tagging.ascii "[o"]).isSome = true := by kernel_rfl
theorem inherited_cells : (branch false command [Objects.Tagging.ascii "[o"]).isSome = true := by kernel_rfl
theorem incorrect_cell : (branch false command [Objects.Tagging.ascii "[X"]).isSome = false := by kernel_rfl

#print axioms JsProof.Test262.StringBoundSplit.PairControls.binding
#print axioms JsProof.Test262.StringBoundSplit.PairControls.all_cells
#print axioms JsProof.Test262.StringBoundSplit.PairControls.inherited_cells
#print axioms JsProof.Test262.StringBoundSplit.PairControls.incorrect_cell

end JsProof.Test262.StringBoundSplit.PairControls
