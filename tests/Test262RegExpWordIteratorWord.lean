import Test262RegExpWordIterator
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpWordIterator.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem word_global : checked r#"var pat=/\w/g;var body='.1a';var cursor=pat[Symbol.matchAll](body);assert.compareIterator(cursor,[matchValidator(['1'],1,body),matchValidator(['a'],2,body)]);var again=cursor.next();assert.sameValue(again.value,undefined);assert(again.done);"# = some true := by kernel_rfl

theorem word_once : checked r#"var pat=/\w/;var body='9_5';var cursor=pat[Symbol.matchAll](body);assert.compareIterator(cursor,[matchValidator(['9'],0,body)]);var again=cursor.next();assert.sameValue(again.value,undefined);assert(again.done);"# = some true := by kernel_rfl

theorem word_empty : checked r#"var pat=/\w/g;var body='...?';var cursor=pat[Symbol.matchAll](body);assert.compareIterator(cursor,[]);var again=cursor.next();assert.sameValue(again.value,undefined);assert(again.done);"# = some true := by kernel_rfl

theorem word_utf16 : checked r#"var pat=/\w/g;var body='\uD800\uDC00_K\u00E9';var cursor=pat[Symbol.matchAll](body);assert.compareIterator(cursor,[matchValidator(['_'],2,body),matchValidator(['K'],3,body)]);var again=cursor.next();assert.sameValue(again.value,undefined);assert(again.done);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpWordIterator.Controls

#print axioms JsProof.Test262.RegExpWordIterator.Controls.word_global
#print axioms JsProof.Test262.RegExpWordIterator.Controls.word_once
#print axioms JsProof.Test262.RegExpWordIterator.Controls.word_empty
#print axioms JsProof.Test262.RegExpWordIterator.Controls.word_utf16
