import Test262RegExpWordFallback
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpWordFallback.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_callable : accepted "function verify(item){RegExp.prototype.exec=item;var re=/\\w/g;var str='.a1';assert.compareIterator(re[Symbol.matchAll](str),[matchValidator(['a'],1,str),matchValidator(['1'],2,str)]);}verify(function(){});" = false := by kernel_rfl

theorem excluded_empty : accepted "function verify(item){RegExp.prototype.exec=item;var re=/\\w/g;var str='.a1';assert.compareIterator(re[Symbol.matchAll](str),[matchValidator(['a'],1,str),matchValidator(['1'],2,str)]);}" = false := by kernel_rfl

theorem excluded_wrong_assignment : accepted "function verify(item){RegExp.prototype.exec=null;var re=/\\w/g;var str='.a1';assert.compareIterator(re[Symbol.matchAll](str),[matchValidator(['a'],1,str),matchValidator(['1'],2,str)]);}verify('plain');verify(12);verify(false);verify(Symbol());verify(null);" = false := by kernel_rfl

theorem excluded_shadow : accepted "function verify(item){RegExp.prototype.exec=item;var item=/\\w/g;var str='.a1';assert.compareIterator(re[Symbol.matchAll](str),[matchValidator(['a'],1,str),matchValidator(['1'],2,str)]);}verify('plain');verify(12);verify(false);verify(Symbol());verify(null);" = false := by kernel_rfl

theorem excluded_validator : accepted "function verify(matchValidator){RegExp.prototype.exec=item;var re=/\\w/g;var str='.a1';assert.compareIterator(re[Symbol.matchAll](str),[matchValidator(['a'],1,str),matchValidator(['1'],2,str)]);}verify('plain');verify(12);verify(false);verify(Symbol());verify(null);" = false := by kernel_rfl

theorem excluded_extra : accepted "function verify(item){RegExp.prototype.exec=item;var re=/\\w/g;var str='.a1';assert.compareIterator(re[Symbol.matchAll](str),[matchValidator(['a'],1,str),matchValidator(['1'],2,str)]);}verify('plain');verify(12);verify(false);verify(Symbol());verify(null);assert(false);" = false := by kernel_rfl

end JsProof.Test262.RegExpWordFallback.Boundary

#print axioms JsProof.Test262.RegExpWordFallback.Boundary.excluded_callable
#print axioms JsProof.Test262.RegExpWordFallback.Boundary.excluded_empty
#print axioms JsProof.Test262.RegExpWordFallback.Boundary.excluded_wrong_assignment
#print axioms JsProof.Test262.RegExpWordFallback.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpWordFallback.Boundary.excluded_validator
#print axioms JsProof.Test262.RegExpWordFallback.Boundary.excluded_extra
