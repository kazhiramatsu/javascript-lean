import Test262RegExpWordIterator
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpWordIterator.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_upper : accepted "var pat=/\\W/g;var body='.1a';var cursor=pat[Symbol.matchAll](body);assert.compareIterator(cursor,[matchValidator(['1'],1,body),matchValidator(['a'],2,body)]);var again=cursor.next();assert.sameValue(again.value,undefined);assert(again.done);" = false := by kernel_rfl

theorem excluded_unicode : accepted "var pat=/\\w/gu;var body='.1a';var cursor=pat[Symbol.matchAll](body);assert.compareIterator(cursor,[matchValidator(['1'],1,body),matchValidator(['a'],2,body)]);var again=cursor.next();assert.sameValue(again.value,undefined);assert(again.done);" = false := by kernel_rfl

theorem excluded_flag_gap : accepted "var pat=/\\w/ g;var body='.1a';var cursor=pat[Symbol.matchAll](body);assert.compareIterator(cursor,[matchValidator(['1'],1,body),matchValidator(['a'],2,body)]);var again=cursor.next();assert.sameValue(again.value,undefined);assert(again.done);" = false := by kernel_rfl

theorem excluded_double : accepted "var pat=/\\w/gg;var body='.1a';var cursor=pat[Symbol.matchAll](body);assert.compareIterator(cursor,[matchValidator(['1'],1,body),matchValidator(['a'],2,body)]);var again=cursor.next();assert.sameValue(again.value,undefined);assert(again.done);" = false := by kernel_rfl

theorem excluded_wrong_symbol : accepted "var pat=/\\w/g;var body='.1a';var cursor=pat[Symbol.match](body);assert.compareIterator(cursor,[matchValidator(['1'],1,body),matchValidator(['a'],2,body)]);var again=cursor.next();assert.sameValue(again.value,undefined);assert(again.done);" = false := by kernel_rfl

theorem excluded_alias : accepted "var pat=/\\w/g;var body='.1a';var cursor=pat[Symbol.matchAll](body);assert.compareIterator(cursor,[matchValidator(['1'],1,body),matchValidator(['a'],2,body)]);var again=pat.next();assert.sameValue(again.value,undefined);assert(again.done);" = false := by kernel_rfl

theorem excluded_shadow : accepted "var matchValidator=/\\w/g;var body='.1a';var cursor=pat[Symbol.matchAll](body);assert.compareIterator(cursor,[matchValidator(['1'],1,body),matchValidator(['a'],2,body)]);var again=cursor.next();assert.sameValue(again.value,undefined);assert(again.done);" = false := by kernel_rfl

theorem excluded_overflow : accepted "var pat=/\\w/g;var body='.1a';var cursor=pat[Symbol.matchAll](body);assert.compareIterator(cursor,[matchValidator(['1'],9007199254740992,body),matchValidator(['a'],2,body)]);var again=cursor.next();assert.sameValue(again.value,undefined);assert(again.done);" = false := by kernel_rfl

theorem excluded_trailing : accepted "var pat=/\\w/g;var body='.1a';var cursor=pat[Symbol.matchAll](body);assert.compareIterator(cursor,[matchValidator(['1'],1,body),matchValidator(['a'],2,body)]);var again=cursor.next();assert.sameValue(again.value,undefined);assert(again.done);throw 1;" = false := by kernel_rfl

end JsProof.Test262.RegExpWordIterator.Boundary

#print axioms JsProof.Test262.RegExpWordIterator.Boundary.excluded_upper
#print axioms JsProof.Test262.RegExpWordIterator.Boundary.excluded_unicode
#print axioms JsProof.Test262.RegExpWordIterator.Boundary.excluded_flag_gap
#print axioms JsProof.Test262.RegExpWordIterator.Boundary.excluded_double
#print axioms JsProof.Test262.RegExpWordIterator.Boundary.excluded_wrong_symbol
#print axioms JsProof.Test262.RegExpWordIterator.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpWordIterator.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpWordIterator.Boundary.excluded_overflow
#print axioms JsProof.Test262.RegExpWordIterator.Boundary.excluded_trailing
