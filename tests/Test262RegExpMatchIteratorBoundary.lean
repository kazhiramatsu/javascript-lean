import Test262RegExpMatchIterator
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpMatchIterator.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_wrong_symbol : accepted "function check(x){var rx=/\\w/g;rx.constructor={[Symbol.match]:x};var source='x+4';assert.compareIterator(rx[Symbol.matchAll](source),[matchValidator(['x'],0,source),matchValidator(['4'],2,source)]);}check(null);check(undefined);" = false := by kernel_rfl

theorem excluded_wrong_parameter : accepted "function check(x){var rx=/\\w/g;rx.constructor={[Symbol.species]:source};var source='x+4';assert.compareIterator(rx[Symbol.matchAll](source),[matchValidator(['x'],0,source),matchValidator(['4'],2,source)]);}check(null);check(undefined);" = false := by kernel_rfl

theorem excluded_shadow : accepted "function check(source){var rx=/\\w/g;rx.constructor={[Symbol.species]:x};var source='x+4';assert.compareIterator(rx[Symbol.matchAll](source),[matchValidator(['x'],0,source),matchValidator(['4'],2,source)]);}check(null);check(undefined);" = false := by kernel_rfl

theorem excluded_empty_calls : accepted "function check(x){var rx=/\\w/g;rx.constructor={[Symbol.species]:x};var source='x+4';assert.compareIterator(rx[Symbol.matchAll](source),[matchValidator(['x'],0,source),matchValidator(['4'],2,source)]);}" = false := by kernel_rfl

theorem excluded_unknown_value : accepted "function check(x){var rx=/\\w/g;rx.constructor={[Symbol.species]:x};var source='x+4';assert.compareIterator(rx[Symbol.matchAll](source),[matchValidator(['x'],0,source),matchValidator(['4'],2,source)]);}check(true);check(undefined);" = false := by kernel_rfl

theorem excluded_line : accepted "var source='x+4';var input={toString(){return\nsource;}};var rx=/\\w/g;assert.compareIterator(rx[Symbol.matchAll](input),[matchValidator(['x'],0,source),matchValidator(['4'],2,source)]);" = false := by kernel_rfl

theorem excluded_getter : accepted "var rx=/\\w/;Object.defineProperty(rx,'flags',{get:'g'});var source='x+4';assert.compareIterator(rx[Symbol.matchAll](source),[matchValidator(['x'],0,source),matchValidator(['4'],2,source)]);" = false := by kernel_rfl

theorem excluded_method : accepted "function check(x){var rx=/\\w/g;rx.constructor={[Symbol.species]:x};var source='x+4';assert.compareIterator(rx[Symbol.match](source),[matchValidator(['x'],0,source),matchValidator(['4'],2,source)]);}check(null);check(undefined);" = false := by kernel_rfl

end JsProof.Test262.RegExpMatchIterator.Boundary

#print axioms JsProof.Test262.RegExpMatchIterator.Boundary.excluded_wrong_symbol
#print axioms JsProof.Test262.RegExpMatchIterator.Boundary.excluded_wrong_parameter
#print axioms JsProof.Test262.RegExpMatchIterator.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpMatchIterator.Boundary.excluded_empty_calls
#print axioms JsProof.Test262.RegExpMatchIterator.Boundary.excluded_unknown_value
#print axioms JsProof.Test262.RegExpMatchIterator.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpMatchIterator.Boundary.excluded_getter
#print axioms JsProof.Test262.RegExpMatchIterator.Boundary.excluded_method
