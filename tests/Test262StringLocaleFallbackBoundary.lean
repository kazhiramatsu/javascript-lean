import Test262StringLocaleFallback
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLocaleFallback.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringLocaleFallback.lexAll s | return false
  return (StringLocaleFallback.parse ts).isSome

theorem excluded_wrong_site : admitted r#"var item = {
  toString:function() { return {}; },
  valueOf:function() { return 1; }
};
item.toLocaleLowerCase = String.prototype.toLocaleUpperCase;
if(item.toLocaleLowerCase() !== "1") { throw new Test262Error('value'); }
if(item.toLocaleLowerCase().length !== 1) { throw new Test262Error('size'); }"# = false := by kernel_rfl
theorem excluded_ordinary : admitted r#"var item = {
  toString:function() { return {}; },
  valueOf:function() { return 1; }
};
item.toLowerCase = String.prototype.toLowerCase;
if(item.toLowerCase() !== "1") { throw new Test262Error('value'); }
if(item.toLowerCase().length !== 1) { throw new Test262Error('size'); }"# = false := by kernel_rfl
theorem excluded_aborts : admitted r#"var item = {
  toString:function() { return 1; },
  valueOf:function() { return 1; }
};
item.toLocaleLowerCase = String.prototype.toLocaleLowerCase;
if(item.toLocaleLowerCase() !== "1") { throw new Test262Error('value'); }
if(item.toLocaleLowerCase().length !== 1) { throw new Test262Error('size'); }"# = false := by kernel_rfl
theorem excluded_later : admitted r#"var item = {
  toString:function() { return {}; },
  valueOf:function() { return 1; }
};
item.toLocaleLowerCase = String.prototype.toLocaleLowerCase;
if(item.toLocaleLowerCase() !== "1") { throw new Test262Error('value'); }
if(item.toLocaleLowerCase().length !== 1) { throw new Test262Error('size'); }print(0);"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"var item = {
  toString:function() { return {}; },
  valueOf:function() { return 1; }
};
item.toLocaleLowerCase = String.prototype.toLocaleLowerCase;
if(item.toLocaleLowerCase() !== "1") { throw new Test262Error('value'); }
"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var item = {
  valueOf:function() { return {}; },
  valueOf:function() { return 1; }
};
item.toLocaleLowerCase = String.prototype.toLocaleLowerCase;
if(item.toLocaleLowerCase() !== "1") { throw new Test262Error('value'); }
if(item.toLocaleLowerCase().length !== 1) { throw new Test262Error('size'); }"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"var item = {
  toString:function() { return
{}; },
  valueOf:function() { return 1; }
};
item.toLocaleLowerCase = String.prototype.toLocaleLowerCase;
if(item.toLocaleLowerCase() !== "1") { throw new Test262Error('value'); }
if(item.toLocaleLowerCase().length !== 1) { throw new Test262Error('size'); }"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleFallback.Boundary.excluded_wrong_site
#print axioms JsProof.Test262.StringLocaleFallback.Boundary.excluded_ordinary
#print axioms JsProof.Test262.StringLocaleFallback.Boundary.excluded_aborts
#print axioms JsProof.Test262.StringLocaleFallback.Boundary.excluded_later
#print axioms JsProof.Test262.StringLocaleFallback.Boundary.excluded_missing
#print axioms JsProof.Test262.StringLocaleFallback.Boundary.excluded_duplicate
#print axioms JsProof.Test262.StringLocaleFallback.Boundary.excluded_newline

end JsProof.Test262.StringLocaleFallback.Boundary
