import Test262StringReplaceCoerce
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringReplaceCoerce.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringReplaceCoerce.lexAll s | none
  let c ← StringReplaceCoerce.parse ts
  return StringReplaceCoerce.check c

theorem wrong_argument_class : checked r#"var term={toString:function(){return /d/}}; var box=new Object(5); Object.prototype.replace=String.prototype.replace;
try { var done=box.replace(term,4)==='x'; throw new Test262Error('missing'); } catch(err){ if(err instanceof TypeError){ throw new Test262Error('wrong class'); } }"# = some false := by kernel_rfl
theorem wrong_replacement_class : checked r#"var rx=/f/i; var box=new Number(8); Number.prototype.replace=String.prototype.replace; var term={toString:function(){return function(a,b,c){return b+'x';};}}
try { var done=box.replace(rx,term)==='x'; throw new Test262Error('missing'); } catch(err){ if(err instanceof TypeError){ throw new Test262Error('wrong class'); } }"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringReplaceCoerce.Wrong.wrong_argument_class
#print axioms JsProof.Test262.StringReplaceCoerce.Wrong.wrong_replacement_class

end JsProof.Test262.StringReplaceCoerce.Wrong
