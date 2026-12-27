import Test262StringMutation
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringMutation.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem chain_slot : checked r#"if(String.prototype!=''){throw new Test262Error('empty '+String.prototype);} if(String.prototype.constructor!==String){throw new Test262Error('ctor '+String.prototype.constructor);}"# = some true := by kernel_rfl

theorem chain_ancestor : checked r#"if(!(Object.prototype.isPrototypeOf(String.prototype))){throw new Test262Error('ancestor '+Object.prototype.isPrototypeOf(String.prototype));}"# = some true := by kernel_rfl

theorem chain_alias : checked r#"var C=String.prototype.constructor; var x=new C('yo'); if(x!='yo'){throw new Test262Error('text '+x);} if(!(String.prototype.isPrototypeOf(x))){throw new Test262Error('origin '+String.prototype.isPrototypeOf(x));} var tag='[object '+'String'+']'; delete String.prototype.toString; if(x.toString()!==tag){throw new Test262Error('bad '+x.toString()+' wanted '+tag);}"# = some true := by kernel_rfl

theorem chain_missing : checked r#"if(!(String.prototype.isPrototypeOf(String.prototype))){throw new Test262Error('self');}"# = some false := by kernel_rfl

theorem chain_strict : checked r#"var c=String.prototype.constructor; var item=new c('q'); if(item!=='q'){throw new Test262Error('identity');}"# = some false := by kernel_rfl

theorem chain_tag : checked r#"delete String.prototype.toString; if(String.prototype.toString()!='[object String]'){throw new Test262Error('type');}"# = some true := by kernel_rfl

end JsProof.Test262.StringMutation.Controls

#print axioms JsProof.Test262.StringMutation.Controls.chain_slot
#print axioms JsProof.Test262.StringMutation.Controls.chain_ancestor
#print axioms JsProof.Test262.StringMutation.Controls.chain_alias
#print axioms JsProof.Test262.StringMutation.Controls.chain_missing
#print axioms JsProof.Test262.StringMutation.Controls.chain_strict
#print axioms JsProof.Test262.StringMutation.Controls.chain_tag
