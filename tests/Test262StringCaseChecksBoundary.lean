import Test262StringCaseChecks
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCaseChecks.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_skip : accepted "var input={toString:function(){return 'a𝓑';}};\nvar actual=new String(input).toUpperCase();\nvar goal='A𝓑';\nif(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}\nif(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}\nif(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}\nfor(var i=1;i<goal.length;i++){if(actual[i]!==goal[i]){throw new Test262Error('unit '+i+' expected '+goal[i]+' found '+actual[i]);}}" = false := by kernel_rfl

theorem excluded_guard : accepted "var input={toString:function(){return 'a𝓑';}};\nvar actual=new String(input).toUpperCase();\nvar goal='A𝓑';\nif(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}\nif(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}\nif(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}\nfor(var i=0;i<=goal.length;i++){if(actual[i]!==goal[i]){throw new Test262Error('unit '+i+' expected '+goal[i]+' found '+actual[i]);}}" = false := by kernel_rfl

theorem excluded_operator : accepted "var input={toString:function(){return 'a𝓑';}};\nvar actual=new String(input).toUpperCase();\nvar goal='A𝓑';\nif(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}\nif(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}\nif(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}\nfor(var i=0;i??goal.length;i++){if(actual[i]!==goal[i]){throw new Test262Error('unit '+i+' expected '+goal[i]+' found '+actual[i]);}}" = false := by kernel_rfl

theorem excluded_step : accepted "var input={toString:function(){return 'a𝓑';}};\nvar actual=new String(input).toUpperCase();\nvar goal='A𝓑';\nif(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}\nif(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}\nif(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}\nfor(var i=0;i<goal.length;i\n++){if(actual[i]!==goal[i]){throw new Test262Error('unit '+i+' expected '+goal[i]+' found '+actual[i]);}}" = false := by kernel_rfl

theorem excluded_mismatch : accepted "var input={toString:function(){return 'a𝓑';}};\nvar actual=new String(input).toUpperCase();\nvar goal='A𝓑';\nif(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}\nif(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}\nif(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}\nfor(var i=0;i<goal.length;i++){if(actual[i]!==goal[0]){throw new Test262Error('unit '+i+' expected '+goal[i]+' found '+actual[i]);}}" = false := by kernel_rfl

theorem excluded_key : accepted "var input={toString:function(){return 'a𝓑';}};\nvar actual=new String(input).toUpperCase();\nvar goal='A𝓑';\nif(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}\nif(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}\nif(actual.input!==goal.index){throw new Test262Error('mismatch '+actual.input);}\nfor(var i=0;i<goal.length;i++){if(actual[i]!==goal[i]){throw new Test262Error('unit '+i+' expected '+goal[i]+' found '+actual[i]);}}" = false := by kernel_rfl

theorem excluded_alias : accepted "var input={toString:function(){return 'a𝓑';}};\nvar actual=new String(input).toUpperCase();\nvar input='A𝓑';\nif(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}\nif(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}\nif(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}\nfor(var i=0;i<goal.length;i++){if(actual[i]!==goal[i]){throw new Test262Error('unit '+i+' expected '+goal[i]+' found '+actual[i]);}}" = false := by kernel_rfl

theorem excluded_effect : accepted "var input={toString:function(){return 'a𝓑';}};\nvar actual=new String(input).toUpperCase();\nvar goal='A𝓑';\nif(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}\nif(actual.index!==goal.index){throw new Test262Error('mismatch '+call());}\nif(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}\nfor(var i=0;i<goal.length;i++){if(actual[i]!==goal[i]){throw new Test262Error('unit '+i+' expected '+goal[i]+' found '+actual[i]);}}" = false := by kernel_rfl

theorem excluded_global : accepted "var String={toString:function(){return 'a𝓑';}};\nvar actual=new String(input).toUpperCase();\nvar goal='A𝓑';\nif(actual.length!==goal.length){throw new Test262Error('mismatch '+actual.length);}\nif(actual.index!==goal.index){throw new Test262Error('mismatch '+actual.index);}\nif(actual.input!==goal.input){throw new Test262Error('mismatch '+actual.input);}\nfor(var i=0;i<goal.length;i++){if(actual[i]!==goal[i]){throw new Test262Error('unit '+i+' expected '+goal[i]+' found '+actual[i]);}}" = false := by kernel_rfl

theorem excluded_line : accepted "var recv={toString:function(){throw\n'bad';}}\nrecv.toUpperCase=String.prototype.toUpperCase;\ntry{var result=recv.toUpperCase();throw new Test262Error('not reached');} catch (err) {\nif(err!=='bad'){throw new Test262Error('unexpected failure');}\n}" = false := by kernel_rfl

theorem excluded_shadow : accepted "var recv={toString:function(){throw 'bad';}}\nrecv.toUpperCase=String.prototype.toUpperCase;\ntry{var result=recv.toUpperCase();throw new Test262Error('not reached');} catch (recv) {\nif(err!=='bad'){throw new Test262Error('unexpected failure');}\n}" = false := by kernel_rfl

theorem excluded_foreign : accepted "var recv={toString:function(){throw 'bad';}}\nrecv.toUpperCase=String.prototype.toUpperCase;\ntry{var result=recv.toUpperCase();throw new Test262Error('not reached');} catch (err) {\nif(other!=='bad'){throw new Test262Error('unexpected failure');}\n}" = false := by kernel_rfl

theorem excluded_method : accepted "var recv={toString:function(){throw 'bad';}}\nrecv.toUpperCase=String.prototype.toLowerCase;\ntry{var result=recv.toUpperCase();throw new Test262Error('not reached');} catch (err) {\nif(err!=='bad'){throw new Test262Error('unexpected failure');}\n}" = false := by kernel_rfl

theorem excluded_sentinel : accepted "var recv={toString:function(){throw 'bad';}}\nrecv.toUpperCase=String.prototype.toUpperCase;\ntry{var result=recv.toUpperCase();} catch (err) {\nif(err!=='bad'){throw new Test262Error('unexpected failure');}\n}" = false := by kernel_rfl

theorem excluded_suffix : accepted "var recv={toString:function(){throw 'bad';}}\nrecv.toUpperCase=String.prototype.toUpperCase;\ntry{var result=recv.toUpperCase();throw new Test262Error('not reached');} catch (err) {\nif(err!=='bad'){throw new Test262Error('unexpected failure');}\n}run();" = false := by kernel_rfl

end JsProof.Test262.StringCaseChecks.Boundary

#print axioms JsProof.Test262.StringCaseChecks.Boundary.excluded_skip
#print axioms JsProof.Test262.StringCaseChecks.Boundary.excluded_guard
#print axioms JsProof.Test262.StringCaseChecks.Boundary.excluded_operator
#print axioms JsProof.Test262.StringCaseChecks.Boundary.excluded_step
#print axioms JsProof.Test262.StringCaseChecks.Boundary.excluded_mismatch
#print axioms JsProof.Test262.StringCaseChecks.Boundary.excluded_key
#print axioms JsProof.Test262.StringCaseChecks.Boundary.excluded_alias
#print axioms JsProof.Test262.StringCaseChecks.Boundary.excluded_effect
#print axioms JsProof.Test262.StringCaseChecks.Boundary.excluded_global
#print axioms JsProof.Test262.StringCaseChecks.Boundary.excluded_line
#print axioms JsProof.Test262.StringCaseChecks.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringCaseChecks.Boundary.excluded_foreign
#print axioms JsProof.Test262.StringCaseChecks.Boundary.excluded_method
#print axioms JsProof.Test262.StringCaseChecks.Boundary.excluded_sentinel
#print axioms JsProof.Test262.StringCaseChecks.Boundary.excluded_suffix
