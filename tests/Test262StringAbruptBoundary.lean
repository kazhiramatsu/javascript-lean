import Test262StringAbrupt
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringAbrupt.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem wrong_catch : accepted "var first={toString:function(){throw 'query';}}\nvar second={valueOf:function(){throw 'offset';}}\nvar source='q';\ntry{var answer=source.indexOf(first,second);throw new Test262Error('missing exception');}catch(problem){if(answer!=='query'){throw new Test262Error('unexpected '+problem);}}" = false := by kernel_rfl

theorem result_shadow : accepted "var first={toString:function(){throw 'query';}}\nvar second={valueOf:function(){throw 'offset';}}\nvar source='q';\ntry{var first=source.indexOf(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='query'){throw new Test262Error('unexpected '+problem);}}" = false := by kernel_rfl

theorem catch_shadow : accepted "var first={toString:function(){throw 'query';}}\nvar second={valueOf:function(){throw 'offset';}}\nvar source='q';\ntry{var answer=source.indexOf(first,second);throw new Test262Error('missing exception');}catch(first){if(first!=='query'){throw new Test262Error('unexpected '+first);}}" = false := by kernel_rfl

theorem unknown_name : accepted "var first={toString:function(){throw 'query';}}\nvar second={valueOf:function(){throw 'offset';}}\nvar source='q';\ntry{var answer=source.indexOf(third,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='query'){throw new Test262Error('unexpected '+problem);}}" = false := by kernel_rfl

theorem late_reference : accepted "var first={toString:function(){throw 'query';}}\nvar second={valueOf:function(){throw 'offset';}}\nvar source='q';\ntry{var answer=source.indexOf(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='query'){throw new Test262Error('unexpected '+problem);}}var later=1;" = false := by kernel_rfl

theorem dynamic_result : accepted "var first={toString:function(){throw source;}}\nvar second={valueOf:function(){throw 'offset';}}\nvar source='q';\ntry{var answer=source.indexOf(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='query'){throw new Test262Error('unexpected '+problem);}}" = false := by kernel_rfl

theorem new_line : accepted "var first={toString:function(){throw\n'query';}}\nvar second={valueOf:function(){throw 'offset';}}\nvar source='q';\ntry{var answer=source.indexOf(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='query'){throw new Test262Error('unexpected '+problem);}}" = false := by kernel_rfl

theorem comment_line : accepted "var first={toString:function(){return/*\r\n*/'thirteen';}}\nvar second={valueOf:function(){throw 'offset';}}\nvar source='q';\ntry{var answer=source.indexOf(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='offset'){throw new Test262Error('unexpected '+problem);}}" = false := by kernel_rfl

theorem duplicates : accepted "var first={toString(){},toString:function(){throw 'query';}}\nvar second={valueOf:function(){throw 'offset';}}\nvar source='q';\ntry{var answer=source.indexOf(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='query'){throw new Test262Error('unexpected '+problem);}}" = false := by kernel_rfl

theorem changed_method : accepted "var first={toString:function(){throw 'query';}}\nvar second={valueOf:function(){throw 'offset';}}\nvar source=new Number(41.75);\nNumber.prototype.slice=String.prototype.indexOf;\ntry{var answer=source.indexOf(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='query'){throw new Test262Error('unexpected '+problem);}}" = false := by kernel_rfl

theorem replaced_call : accepted "var first={toString:function(){throw 'query';}}\nvar second={valueOf:function(){throw 'offset';}}\nvar source=new Number(41.75);\nNumber.prototype.indexOf=String.prototype.indexOf;\ntry{var answer=source.lastIndexOf(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='query'){throw new Test262Error('unexpected '+problem);}}" = false := by kernel_rfl

theorem unrelated_guard : accepted "var first={toString:function(){throw 'query';}}\nvar second={valueOf:function(){throw 'offset';}}\nvar source='q';\ntry{var answer=source.indexOf(first,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='query'){throw new Test262Error('unexpected '+called());}}" = false := by kernel_rfl

theorem symbol_shadow : accepted "var Symbol={toString:function(){throw 'query';}}\nvar second={valueOf:function(){throw 'offset';}}\nvar source='q';\ntry{var answer=source.indexOf(Symbol,second);throw new Test262Error('missing exception');}catch(problem){if(problem!=='query'){throw new Test262Error('unexpected '+problem);}}" = false := by kernel_rfl

end JsProof.Test262.StringAbrupt.Boundary

#print axioms JsProof.Test262.StringAbrupt.Boundary.wrong_catch
#print axioms JsProof.Test262.StringAbrupt.Boundary.result_shadow
#print axioms JsProof.Test262.StringAbrupt.Boundary.catch_shadow
#print axioms JsProof.Test262.StringAbrupt.Boundary.unknown_name
#print axioms JsProof.Test262.StringAbrupt.Boundary.late_reference
#print axioms JsProof.Test262.StringAbrupt.Boundary.dynamic_result
#print axioms JsProof.Test262.StringAbrupt.Boundary.new_line
#print axioms JsProof.Test262.StringAbrupt.Boundary.comment_line
#print axioms JsProof.Test262.StringAbrupt.Boundary.duplicates
#print axioms JsProof.Test262.StringAbrupt.Boundary.changed_method
#print axioms JsProof.Test262.StringAbrupt.Boundary.replaced_call
#print axioms JsProof.Test262.StringAbrupt.Boundary.unrelated_guard
#print axioms JsProof.Test262.StringAbrupt.Boundary.symbol_shadow
