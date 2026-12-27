import Test262StringCaseFallback
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCaseFallback.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_direct : accepted "var subject={toString:function(){return '12';},valueOf:function(){return 12;}}\nsubject.toLowerCase=String.prototype.toLowerCase;\nif(subject.toLowerCase()!=='12'){throw new Test262Error('text '+subject.toLowerCase());}\nif(subject.toLowerCase().length!==2){throw new Test262Error('length '+subject.toLowerCase().length);}" = false := by kernel_rfl

theorem excluded_shadow : accepted "var String={toString:function(){return {};},valueOf:function(){return 12;}}\nsubject.toLowerCase=String.prototype.toLowerCase;\nif(subject.toLowerCase()!=='12'){throw new Test262Error('text '+subject.toLowerCase());}\nif(subject.toLowerCase().length!==2){throw new Test262Error('length '+subject.toLowerCase().length);}" = false := by kernel_rfl

theorem excluded_other : accepted "var subject={toString:function(){return {};},toString:function(){return 12;}}\nsubject.toLowerCase=String.prototype.toLowerCase;\nif(subject.toLowerCase()!=='12'){throw new Test262Error('text '+subject.toLowerCase());}\nif(subject.toLowerCase().length!==2){throw new Test262Error('length '+subject.toLowerCase().length);}" = false := by kernel_rfl

theorem excluded_repeat : accepted "var subject={toString:function(){return {};},valueOf:function(){return 12;}}\nsubject.toLowerCase=String.prototype.toLowerCase;\nif(subject.toLowerCase()!=='12'){throw new Test262Error('text '+subject.toLowerCase());}\nif(subject.toUpperCase().length!==2){throw new Test262Error('length '+subject.toLowerCase().length);}" = false := by kernel_rfl

theorem excluded_missing : accepted "var subject={toString:function(){return {};},valueOf:function(){return 12;}}\nsubject.toLowerCase=String.prototype.toLowerCase;\nif(subject.toLowerCase()!=='12'){throw new Test262Error('text '+subject.toLowerCase());}" = false := by kernel_rfl

theorem excluded_effect : accepted "var subject={toString:function(){sideEffect();return {};},valueOf:function(){return 12;}}\nsubject.toLowerCase=String.prototype.toLowerCase;\nif(subject.toLowerCase()!=='12'){throw new Test262Error('text '+subject.toLowerCase());}\nif(subject.toLowerCase().length!==2){throw new Test262Error('length '+subject.toLowerCase().length);}" = false := by kernel_rfl

theorem excluded_argument : accepted "var subject={toString:function(){return {};},valueOf:function(){return 12;}}\nsubject.toLowerCase=String.prototype.toLowerCase;\nif(subject.toLowerCase(0)!=='12'){throw new Test262Error('text '+subject.toLowerCase());}\nif(subject.toLowerCase().length!==2){throw new Test262Error('length '+subject.toLowerCase().length);}" = false := by kernel_rfl

theorem excluded_handler : accepted "var recv={valueOf:function(){throw 'Upper';},toString:function(){return {};}}\nrecv.toLowerCase=String.prototype.toLowerCase;\ntry{var result=recv.toLowerCase();throw new Test262Error('not reached');} catch (other) {\nif(err!=='Upper'){throw new Test262Error('unexpected failure');}\n}" = false := by kernel_rfl

theorem excluded_unterminated : accepted "var recv={valueOf:function(){throw\n'Upper';},toString:function(){return {};}}\nrecv.toLowerCase=String.prototype.toLowerCase;\ntry{var result=recv.toLowerCase();throw new Test262Error('not reached');} catch (err) {\nif(err!=='Upper'){throw new Test262Error('unexpected failure');}\n}" = false := by kernel_rfl

theorem excluded_finally : accepted "var recv={valueOf:function(){throw 'Upper';},toString:function(){return {};}}\nrecv.toLowerCase=String.prototype.toLowerCase;\ntry{var result=recv.toLowerCase();throw new Test262Error('not reached');} catch (err) {\nif(err!=='Upper'){throw new Test262Error('unexpected failure');}\n}finally{}" = false := by kernel_rfl

end JsProof.Test262.StringCaseFallback.Boundary

#print axioms JsProof.Test262.StringCaseFallback.Boundary.excluded_direct
#print axioms JsProof.Test262.StringCaseFallback.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringCaseFallback.Boundary.excluded_other
#print axioms JsProof.Test262.StringCaseFallback.Boundary.excluded_repeat
#print axioms JsProof.Test262.StringCaseFallback.Boundary.excluded_missing
#print axioms JsProof.Test262.StringCaseFallback.Boundary.excluded_effect
#print axioms JsProof.Test262.StringCaseFallback.Boundary.excluded_argument
#print axioms JsProof.Test262.StringCaseFallback.Boundary.excluded_handler
#print axioms JsProof.Test262.StringCaseFallback.Boundary.excluded_unterminated
#print axioms JsProof.Test262.StringCaseFallback.Boundary.excluded_finally
