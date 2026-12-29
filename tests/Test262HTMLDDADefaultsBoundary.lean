import Test262HTMLDDADefaults
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDADefaults.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := HTMLDDADefaults.lexAll s | return false
  return (HTMLDDADefaults.parse ts).isSome

theorem excluded_shadow : admitted r#"let hits=0;const inc=function(){hits+=1;};const pick=(a=inc())=>a;const obj=$262.IsHTMLDDA;assert.sameValue(pick(obj),obj);assert.sameValue(hits,0);function tail(a,inc=inc()){return b;}assert.sameValue(tail(1,obj),obj);assert.sameValue(hits,0);"# = false := by kernel_rfl
theorem excluded_wrong_return : admitted r#"let hits=0;const inc=function(){hits+=1;};const pick=(a=inc())=>a;const obj=$262.IsHTMLDDA;assert.sameValue(pick(obj),obj);assert.sameValue(hits,0);function tail(a,b=inc()){return a;}assert.sameValue(tail(1,obj),obj);assert.sameValue(hits,0);"# = false := by kernel_rfl
theorem excluded_different_counter : admitted r#"let hits=0;const inc=function(){unbound+=1;};const pick=(a=inc())=>a;const obj=$262.IsHTMLDDA;assert.sameValue(pick(obj),obj);assert.sameValue(hits,0);function tail(a,b=inc()){return b;}assert.sameValue(tail(1,obj),obj);assert.sameValue(hits,0);"# = false := by kernel_rfl
theorem excluded_malformed_counter : admitted r#"let hits=0;const inc=function(){hits+=2;};const pick=(a=inc())=>a;const obj=$262.IsHTMLDDA;assert.sameValue(pick(obj),obj);assert.sameValue(hits,0);function tail(a,b=inc()){return b;}assert.sameValue(tail(1,obj),obj);assert.sameValue(hits,0);"# = false := by kernel_rfl
theorem excluded_bad_reference : admitted r#"var obj=$262.IsHTMLDDA;var hits=0;var inc=function(){hits+=1;};var first;([first=inc()]=[obj]);assert.sameValue(first,obj);assert.sameValue(hits,0);var holder={};([holder.data=inc()]=[obj]);assert.sameValue(holder.other,obj);assert.sameValue(hits,0);"# = false := by kernel_rfl
theorem excluded_reserved : admitted r#"var hits=0;var inc=function(){hits+=1;};var eval,obj=$262.IsHTMLDDA;({eval=inc()}={eval:obj});assert.sameValue(eval,obj);assert.sameValue(hits,0);"# = false := by kernel_rfl
theorem excluded_forbidden_key : admitted r#"var obj=$262.IsHTMLDDA;var hits=0;var inc=function(){hits+=1;};var first;([first=inc()]=[obj]);assert.sameValue(first,obj);assert.sameValue(hits,0);var holder={};([holder.__proto__=inc()]=[obj]);assert.sameValue(holder.__proto__,obj);assert.sameValue(hits,0);"# = false := by kernel_rfl
theorem excluded_wrong_source : admitted r#"let hits=0;const inc=function(){hits+=1;};const obj=$262.IsHTMLDDA;const {item=inc()}={another:obj};assert.sameValue(item,obj);assert.sameValue(hits,0);"# = false := by kernel_rfl
theorem excluded_arrow_lines : admitted r#"let hits=0;const inc=function(){hits+=1;};const pick=(a=inc())
=>a;const obj=$262.IsHTMLDDA;assert.sameValue(pick(obj),obj);assert.sameValue(hits,0);function tail(a,b=inc()){return b;}assert.sameValue(tail(1,obj),obj);assert.sameValue(hits,0);"# = false := by kernel_rfl
theorem excluded_return_lines : admitted r#"let hits=0;const inc=function(){hits+=1;};const pick=(a=inc())=>a;const obj=$262.IsHTMLDDA;assert.sameValue(pick(obj),obj);assert.sameValue(hits,0);function tail(a,b=inc()){return /*
*/ b;}assert.sameValue(tail(1,obj),obj);assert.sameValue(hits,0);"# = false := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDADefaults.Boundary.excluded_shadow
#print axioms JsProof.Test262.HTMLDDADefaults.Boundary.excluded_wrong_return
#print axioms JsProof.Test262.HTMLDDADefaults.Boundary.excluded_different_counter
#print axioms JsProof.Test262.HTMLDDADefaults.Boundary.excluded_malformed_counter
#print axioms JsProof.Test262.HTMLDDADefaults.Boundary.excluded_bad_reference
#print axioms JsProof.Test262.HTMLDDADefaults.Boundary.excluded_reserved
#print axioms JsProof.Test262.HTMLDDADefaults.Boundary.excluded_forbidden_key
#print axioms JsProof.Test262.HTMLDDADefaults.Boundary.excluded_wrong_source
#print axioms JsProof.Test262.HTMLDDADefaults.Boundary.excluded_arrow_lines
#print axioms JsProof.Test262.HTMLDDADefaults.Boundary.excluded_return_lines

end JsProof.Test262.HTMLDDADefaults.Boundary
