import Test262StringReplaceCoerce
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringReplaceCoerce.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringReplaceCoerce.lexAll s | none
  let c ← StringReplaceCoerce.parse ts
  return StringReplaceCoerce.check c

theorem argument : checked r#"var term={toString:function(){return /d/}}; var box=new Object(13.57); Object.prototype.replace=String.prototype.replace;
try { var done=box.replace(term,4)==='x'; throw new Test262Error('missing'); } catch(err){ if(!(err instanceof TypeError)){ throw new Test262Error('wrong class'); } }"# = some true := by kernel_rfl
theorem pattern_hook : checked r#"var rx=/f/i; var box=new Number(13.57); Number.prototype.replace=String.prototype.replace; var term={toString:function(){return function(a,b,c){return b+'x';};}}
try { var done=box.replace(rx,term)==='x'; throw new Test262Error('missing'); } catch(err){ if(!(err instanceof TypeError)){ throw new Test262Error('wrong class'); } }"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringReplaceCoerce.Ordinary.argument
#print axioms JsProof.Test262.StringReplaceCoerce.Ordinary.pattern_hook

end JsProof.Test262.StringReplaceCoerce.Ordinary
