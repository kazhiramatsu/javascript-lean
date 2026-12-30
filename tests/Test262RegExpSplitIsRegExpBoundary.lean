import Test262RegExpSplitIsRegExp
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitIsRegExp.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpSplitIsRegExp.lexAll s | return false
  return (RegExpSplitIsRegExp.parse ts).isSome

theorem excluded_other : admitted r#"var changed=false;var sep=/p/;Object.defineProperty(sep,Symbol.match,{get(){state=true;}});sep[Symbol.split]("pqpr");assert.sameValue(changed,true);"# = false := by kernel_rfl
theorem excluded_indirect : admitted r#"var changed=false;var sep=/p/;Object.defineProperty(sep,Symbol.match,{get(){changed=true;}});obj[Symbol.split]("pqpr");assert.sameValue(changed,true);"# = false := by kernel_rfl
theorem excluded_symbol : admitted r#"var changed=false;var sep=/p/;Object.defineProperty(sep,Symbol.search,{get(){changed=true;}});sep[Symbol.split]("pqpr");assert.sameValue(changed,true);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Symbol=false;var sep=/p/;Object.defineProperty(sep,Symbol.match,{get(){Symbol=true;}});sep[Symbol.split]("pqpr");assert.sameValue(Symbol,true);"# = false := by kernel_rfl
theorem excluded_implicit : admitted r#"var changed=false;sep=/p/;Object.defineProperty(sep,Symbol.match,{get(){changed=true;}});sep[Symbol.split]("pqpr");assert.sameValue(changed,true);"# = false := by kernel_rfl
theorem excluded_late : admitted r#"var changed=false;var sep=/p/;Object.defineProperty(sep,Symbol.match,{get(){changed=true;}});sep[Symbol.split]("pqpr");assert.sameValue(changed,true);sep.exec('a');"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitIsRegExp.Boundary.excluded_other
#print axioms JsProof.Test262.RegExpSplitIsRegExp.Boundary.excluded_indirect
#print axioms JsProof.Test262.RegExpSplitIsRegExp.Boundary.excluded_symbol
#print axioms JsProof.Test262.RegExpSplitIsRegExp.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpSplitIsRegExp.Boundary.excluded_implicit
#print axioms JsProof.Test262.RegExpSplitIsRegExp.Boundary.excluded_late

end JsProof.Test262.RegExpSplitIsRegExp.Boundary
