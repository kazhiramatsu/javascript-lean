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

theorem bad_extra : checked r#"var pat=/\w/;var body='x1';var cursor=pat[Symbol.matchAll](body);assert.compareIterator(cursor,[matchValidator(['x'],0,body),matchValidator(['1'],1,body)]);var again=cursor.next();assert.sameValue(again.value,undefined);assert(again.done);"# = some false := by kernel_rfl

theorem bad_missing : checked r#"var pat=/\w/g;var body='z1';var cursor=pat[Symbol.matchAll](body);assert.compareIterator(cursor,[matchValidator(['z'],0,body)]);var again=cursor.next();assert.sameValue(again.value,undefined);assert(again.done);"# = some false := by kernel_rfl

theorem bad_offset : checked r#"var pat=/\w/g;var body='.1a';var cursor=pat[Symbol.matchAll](body);assert.compareIterator(cursor,[matchValidator(['1'],0,body),matchValidator(['a'],2,body)]);var again=cursor.next();assert.sameValue(again.value,undefined);assert(again.done);"# = some false := by kernel_rfl

theorem bad_entries : checked r#"var pat=/\w/g;var body='.1a';var cursor=pat[Symbol.matchAll](body);assert.compareIterator(cursor,[matchValidator(['1'],1,body),matchValidator(['A'],2,body)]);var again=cursor.next();assert.sameValue(again.value,undefined);assert(again.done);"# = some false := by kernel_rfl

theorem bad_after : checked r#"var pat=/\w/;var body='9_5';var cursor=pat[Symbol.matchAll](body);assert.compareIterator(cursor,[matchValidator(['9'],0,body)]);var again=cursor.next();assert.sameValue(again.value,undefined);assert(!again.done);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpWordIterator.Controls

#print axioms JsProof.Test262.RegExpWordIterator.Controls.bad_extra
#print axioms JsProof.Test262.RegExpWordIterator.Controls.bad_missing
#print axioms JsProof.Test262.RegExpWordIterator.Controls.bad_offset
#print axioms JsProof.Test262.RegExpWordIterator.Controls.bad_entries
#print axioms JsProof.Test262.RegExpWordIterator.Controls.bad_after
