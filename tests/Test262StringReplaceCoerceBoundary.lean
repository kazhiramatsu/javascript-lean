import Test262StringReplaceCoerce
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringReplaceCoerce.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringReplaceCoerce.lexAll s | return false
  return (StringReplaceCoerce.parse ts).isSome

theorem excluded_term_ref : admitted r#"var term={toString:function(){return /d/}}; var box=new Object(13.57); Object.prototype.replace=String.prototype.replace;
try { var done=box.replace(box,4)==='x'; throw new Test262Error('missing'); } catch(err){ if(!(err instanceof TypeError)){ throw new Test262Error('wrong class'); } }"# = false := by kernel_rfl
theorem excluded_wrong_method : admitted r#"var rx=/f/i; var box=new Number(13.57); Number.prototype.match=String.prototype.replace; var term={toString:function(){return function(a,b,c){return b+'x';};}}
try { var done=box.replace(rx,term)==='x'; throw new Test262Error('missing'); } catch(err){ if(!(err instanceof TypeError)){ throw new Test262Error('wrong class'); } }"# = false := by kernel_rfl
theorem excluded_identifier : admitted r#"var term={toString:function(){return /d/}}; var box=new Object(13.57); Object.prototype.replace=String.prototype.replace;
try { var TypeError=box.replace(term,4)==='x'; throw new Test262Error('missing'); } catch(err){ if(!(err instanceof TypeError)){ throw new Test262Error('wrong class'); } }"# = false := by kernel_rfl
theorem excluded_parameter : admitted r#"var rx=/f/i; var box=new Number(13.57); Number.prototype.replace=String.prototype.replace; var term={toString:function(){return function(a,b,c){return d+'x';};}}
try { var done=box.replace(rx,term)==='x'; throw new Test262Error('missing'); } catch(err){ if(!(err instanceof TypeError)){ throw new Test262Error('wrong class'); } }"# = false := by kernel_rfl
theorem excluded_hidden : admitted r#"var rx=/f/i; var box=new Number(13.57); Number.prototype.replace=String.prototype.replace; var term={toString:function(){return function(a,b,c){ping();return b+'x';};}}
try { var done=box.replace(rx,term)==='x'; throw new Test262Error('missing'); } catch(err){ if(!(err instanceof TypeError)){ throw new Test262Error('wrong class'); } }"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var rx=/f/i; var box=new Number(13.57); Number.prototype.replace=String.prototype.replace; var term={toString:function(){return function(a,b,b){return b+'x';};}}
try { var done=box.replace(rx,term)==='x'; throw new Test262Error('missing'); } catch(err){ if(!(err instanceof TypeError)){ throw new Test262Error('wrong class'); } }"# = false := by kernel_rfl
theorem excluded_no_asi : admitted r#"var rx=/f/i; var box=new Number(13.57); Number.prototype.replace=String.prototype.replace; var term={toString:function(){return function(a,b,c){return b+'x';};}} try { var done=box.replace(rx,term)==='x'; throw new Test262Error('missing'); } catch(err){ if(!(err instanceof TypeError)){ throw new Test262Error('wrong class'); } }"# = false := by kernel_rfl
theorem excluded_break_regex : admitted r#"var term={toString:function(){return
/d/}}; var box=new Object(13.57); Object.prototype.replace=String.prototype.replace;
try { var done=box.replace(term,4)==='x'; throw new Test262Error('missing'); } catch(err){ if(!(err instanceof TypeError)){ throw new Test262Error('wrong class'); } }"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var term={toString:function(){return /d/}}; var box=new Object(13.57); Object.prototype.replace=String.prototype.replace;
try { var done=box.replace(term,4)==='x'; throw new Test262Error('missing'); } catch(err){ if(!(err instanceof TypeError)){ throw new Test262Error('wrong class'); } } emit();"# = false := by kernel_rfl

theorem before_brace : admitted r#"var rx=/f/i; var box=new Number(8); Number.prototype.replace=String.prototype.replace; var term={toString:function(){return function(a,b,c){return b+'x'
};}}
// keep this break
try { var done=box.replace(rx,term)==='x'; throw new Test262Error('missing'); } catch(err){ if(!(err instanceof TypeError)){ throw new Test262Error('wrong class'); } }"# = true := by kernel_rfl

theorem excluded_before_statement : admitted r#"var rx=/f/i; var box=new Number(8); Number.prototype.replace=String.prototype.replace; var term={toString:function(){return function(a,b,c){return b+'x' step();};}}
// keep this break
try { var done=box.replace(rx,term)==='x'; throw new Test262Error('missing'); } catch(err){ if(!(err instanceof TypeError)){ throw new Test262Error('wrong class'); } }"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringReplaceCoerce.Boundary.before_brace
#print axioms JsProof.Test262.StringReplaceCoerce.Boundary.excluded_before_statement
#print axioms JsProof.Test262.StringReplaceCoerce.Boundary.excluded_term_ref
#print axioms JsProof.Test262.StringReplaceCoerce.Boundary.excluded_wrong_method
#print axioms JsProof.Test262.StringReplaceCoerce.Boundary.excluded_identifier
#print axioms JsProof.Test262.StringReplaceCoerce.Boundary.excluded_parameter
#print axioms JsProof.Test262.StringReplaceCoerce.Boundary.excluded_hidden
#print axioms JsProof.Test262.StringReplaceCoerce.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringReplaceCoerce.Boundary.excluded_no_asi
#print axioms JsProof.Test262.StringReplaceCoerce.Boundary.excluded_break_regex
#print axioms JsProof.Test262.StringReplaceCoerce.Boundary.excluded_trailing

end JsProof.Test262.StringReplaceCoerce.Boundary
