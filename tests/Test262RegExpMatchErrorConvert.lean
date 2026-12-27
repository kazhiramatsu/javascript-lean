import Test262RegExpMatchError
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpMatchError.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem convert_object : checked r#"var item={toString(){throw new Test262Error('sentinel');}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.matchAll].call(item,'s');});"# = some true := by kernel_rfl

theorem convert_subject : checked r#"var item={valueOf(){throw new Test262Error('sentinel');},toString(){throw new Test262Error('sentinel');}};assert.throws(Test262Error,function(){/sample input/[Symbol.matchAll](item);});"# = some true := by kernel_rfl

theorem convert_number : checked r#"var item=/\w/;item.lastIndex={valueOf(){throw new Test262Error('sentinel');}};assert.throws(Test262Error,function(){item[Symbol.matchAll]('s');});"# = some true := by kernel_rfl

theorem convert_flags : checked r#"var item=/./;Object.defineProperty(item,'flags',{value:{valueOf(){ERROR('unexpected');},toString(){throw new Test262Error('sentinel');}}});assert.throws(Test262Error,function(){item[Symbol.matchAll]('s');});"# = some true := by kernel_rfl

theorem convert_ctor : checked r#"var item=/./;item.constructor={[Symbol.species]:function(){throw new Test262Error('sentinel');}};assert.throws(Test262Error,function(){item[Symbol.matchAll]('s');});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpMatchError.Controls

#print axioms JsProof.Test262.RegExpMatchError.Controls.convert_object
#print axioms JsProof.Test262.RegExpMatchError.Controls.convert_subject
#print axioms JsProof.Test262.RegExpMatchError.Controls.convert_number
#print axioms JsProof.Test262.RegExpMatchError.Controls.convert_flags
#print axioms JsProof.Test262.RegExpMatchError.Controls.convert_ctor
