import Test262StringCaseFallback
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCaseFallback.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem value_number : checked r#"var subject={toString:function(){return {};},valueOf:function(){return 12;}}
subject.toLowerCase=String.prototype.toLowerCase;
if(subject.toLowerCase()!=='12'){throw new Test262Error('text '+subject.toLowerCase());}
if(subject.toLowerCase().length!==2){throw new Test262Error('length '+subject.toLowerCase().length);}"# = some true := by kernel_rfl

theorem value_primitive : checked r#"var subject={toString:function(){return {};},valueOf:function(){return false;}}
subject.toUpperCase=String.prototype.toUpperCase;
if(subject.toUpperCase()!=='FALSE'){throw new Test262Error('text '+subject.toUpperCase());}
if(subject.toUpperCase().length!==5){throw new Test262Error('length '+subject.toUpperCase().length);}"# = some true := by kernel_rfl

theorem value_expansion : checked r#"var subject={toString:function(){return {};},valueOf:function(){return 'ß';}}
subject.toUpperCase=String.prototype.toUpperCase;
if(subject.toUpperCase()!=='SS'){throw new Test262Error('text '+subject.toUpperCase());}
if(subject.toUpperCase().length!==2){throw new Test262Error('length '+subject.toUpperCase().length);}"# = some true := by kernel_rfl

theorem value_astral : checked r#"var subject={toString:function(){return {};},valueOf:function(){return '𝓐';}}
subject.toLowerCase=String.prototype.toLowerCase;
if(subject.toLowerCase()!=='𝓐'){throw new Test262Error('text '+subject.toLowerCase());}
if(subject.toLowerCase().length!==2){throw new Test262Error('length '+subject.toLowerCase().length);}"# = some true := by kernel_rfl

theorem value_wrong_text : checked r#"var subject={toString:function(){return {};},valueOf:function(){return 'Ab';}}
subject.toLowerCase=String.prototype.toLowerCase;
if(subject.toLowerCase()!=='Ab'){throw new Test262Error('text '+subject.toLowerCase());}
if(subject.toLowerCase().length!==2){throw new Test262Error('length '+subject.toLowerCase().length);}"# = some false := by kernel_rfl

theorem value_wrong_length : checked r#"var subject={toString:function(){return {};},valueOf:function(){return 'ß';}}
subject.toUpperCase=String.prototype.toUpperCase;
if(subject.toUpperCase()!=='SS'){throw new Test262Error('text '+subject.toUpperCase());}
if(subject.toUpperCase().length!==1){throw new Test262Error('length '+subject.toUpperCase().length);}"# = some false := by kernel_rfl

end JsProof.Test262.StringCaseFallback.Controls

#print axioms JsProof.Test262.StringCaseFallback.Controls.value_number
#print axioms JsProof.Test262.StringCaseFallback.Controls.value_primitive
#print axioms JsProof.Test262.StringCaseFallback.Controls.value_expansion
#print axioms JsProof.Test262.StringCaseFallback.Controls.value_astral
#print axioms JsProof.Test262.StringCaseFallback.Controls.value_wrong_text
#print axioms JsProof.Test262.StringCaseFallback.Controls.value_wrong_length
