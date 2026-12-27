import TestNegativeResources
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace JsProof.Test262.Negative.ResourceErrors
#print axioms JsProof.Test262.Negative.ResourceErrors.site_iff
#print axioms JsProof.Test262.Negative.ResourceErrors.introducer_iff
#print axioms JsProof.Test262.Negative.ResourceErrors.unescaped
#print axioms JsProof.Test262.Negative.ResourceErrors.Initialized.checked
#print axioms JsProof.Test262.Negative.ResourceErrors.Initialized.every
#print axioms JsProof.Test262.Negative.ResourceErrors.Permitted.checked
#print axioms JsProof.Test262.Negative.ResourceErrors.Permitted.all_initialized
#print axioms JsProof.Test262.Negative.ResourceErrors.Permitted.forbidden_locations
#print axioms JsProof.Test262.Negative.ResourceErrors.same_line
#print axioms JsProof.Test262.Negative.ResourceErrors.declaration_parts
#print axioms JsProof.Test262.Negative.ResourceErrors.check
#print axioms JsProof.Test262.Negative.ResourceErrors.explains
#print axioms JsProof.Test262.Negative.ResourceErrors.sound
#print axioms JsProof.Test262.Negative.ResourceErrors.rejects_sound
#print axioms JsProof.Test262.Negative.ResourceErrors.rejects_both
#print axioms JsProof.Test262.Negative.ResourceErrors.SyntaxError.excludes
example : check false "{using x=null;}" = none := by rfl
example : check true "{using x=null;}" = none := by rfl
example : check false "{using a=null, b=1;}" = none := by rfl
example : check true "{using a=null, b=1;}" = none := by rfl
example : check false "function f(){using x=x;}" = none := by rfl
example : check true "function f(){using x=x;}" = none := by rfl
example : check false "async function f(){await using x=null;}" = none := by rfl
example : check true "async function f(){await using x=null;}" = none := by rfl
example : check false "async function f(){using x=null;}" = none := by rfl
example : check true "async function f(){using x=null;}" = none := by rfl
example : check false "switch(1){case 1:{using a=null;} break;}" = none := by rfl
example : check true "switch(1){case 1:{using a=null;} break;}" = none := by rfl
example : check false "switch(x){default:{using a=1;}}" = none := by rfl
example : check true "switch(x){default:{using a=1;}}" = none := by rfl
example : check false "async function f(){switch(1){case 1:{await using x=null;}}}" = none := by rfl
example : check true "async function f(){switch(1){case 1:{await using x=null;}}}" = none := by rfl
example : check false "{using [x]=null;}" = none := by rfl
example : check true "{using [x]=null;}" = none := by rfl
example : check false "using[key] = null;" = none := by rfl
example : check true "using[key] = null;" = none := by rfl
example : check false "using.value = 1;" = none := by rfl
example : check true "using.value = 1;" = none := by rfl
example : check false "{using\nx=null;}" = none := by rfl
example : check true "{using\nx=null;}" = none := by rfl
example : check false "{using/*\n*/x=null;}" = none := by rfl
example : check true "{using/*\n*/x=null;}" = none := by rfl
example : check false "using\nx=null;" = none := by rfl
example : check true "using\nx=null;" = none := by rfl
example : check false "{using in obj;}" = none := by rfl
example : check true "{using in obj;}" = none := by rfl
example : check false "{using instanceof C;}" = none := by rfl
example : check true "{using instanceof C;}" = none := by rfl
example : check false "async function f(){ await using; }" = none := by rfl
example : check true "async function f(){ await using; }" = none := by rfl
example : check false "async function f(){ await using[key]; }" = none := by rfl
example : check true "async function f(){ await using[key]; }" = none := by rfl
example : check false "{using eval=null;}" = none := by rfl
example : SyntaxError true "{using eval=null;}" := rejects_sound (by rfl)
example : check false "{using arguments=1;}" = none := by rfl
example : SyntaxError true "{using arguments=1;}" := rejects_sound (by rfl)
example : SyntaxError false "using x=null;" := rejects_sound (by rfl)
example : SyntaxError true "using x=null;" := rejects_sound (by rfl)
example : SyntaxError false "await using x=null;" := rejects_sound (by rfl)
example : SyntaxError true "await using x=null;" := rejects_sound (by rfl)
example : SyntaxError false "{using x;}" := rejects_sound (by rfl)
example : SyntaxError true "{using x;}" := rejects_sound (by rfl)
example : SyntaxError false "{using x, y=1;}" := rejects_sound (by rfl)
example : SyntaxError true "{using x, y=1;}" := rejects_sound (by rfl)
example : SyntaxError false "{using x=1, y;}" := rejects_sound (by rfl)
example : SyntaxError true "{using x=1, y;}" := rejects_sound (by rfl)
example : SyntaxError false "function f(){using x;}" := rejects_sound (by rfl)
example : SyntaxError true "function f(){using x;}" := rejects_sound (by rfl)
example : SyntaxError false "async function f(){await using x;}" := rejects_sound (by rfl)
example : SyntaxError true "async function f(){await using x;}" := rejects_sound (by rfl)
example : SyntaxError false "switch(0){case 0:using a=null;break;}" := rejects_sound (by rfl)
example : SyntaxError true "switch(0){case 0:using a=null;break;}" := rejects_sound (by rfl)
example : SyntaxError false "switch(x){default:using a=1;}" := rejects_sound (by rfl)
example : SyntaxError true "switch(x){default:using a=1;}" := rejects_sound (by rfl)
example : SyntaxError false "async function f(){switch(0){default:await using a=null;}}" := rejects_sound (by rfl)
example : SyntaxError true "async function f(){switch(0){default:await using a=null;}}" := rejects_sound (by rfl)
example : SyntaxError false "function f(){await using x=null;}" := rejects_sound (by rfl)
example : SyntaxError true "function f(){await using x=null;}" := rejects_sound (by rfl)
example : SyntaxError false "{using let=null;}" := rejects_sound (by rfl)
example : SyntaxError true "{using let=null;}" := rejects_sound (by rfl)
example : SyntaxError false "{using x=1,x=1;}" := rejects_sound (by rfl)
example : SyntaxError true "{using x=1,x=1;}" := rejects_sound (by rfl)
example : SyntaxError false "{using \\u0078=null,x=null;}" := rejects_sound (by rfl)
example : SyntaxError true "{using \\u0078=null,x=null;}" := rejects_sound (by rfl)
example : SyntaxError false "{using foo=null,b=1,foo=1;}" := rejects_sound (by rfl)
example : SyntaxError true "{using foo=null,b=1,foo=1;}" := rejects_sound (by rfl)
example : check false "{using [x,y]=v;}" = none := by rfl
example : check false "{using [x]=1;}" = none := by rfl
example : check false "{using=1;}" = none := by rfl
example : check false "async function f(){await\nusing x=null;}" = none := by rfl
example : check false "using x=null" = none := by rfl
example : check false "switch(0){case 0:using x; f();}" = none := by rfl
example : check false "async\nfunction f(){await using x;}" = none := by rfl
example : ¬ SyntaxError false "{using x=null;}" := by
  refine control (claim := ⟨⟨.block, false, true⟩, .ordinary ⟨"using", false⟩, [.name "x" true]⟩)
    (by rfl) ?_
  refine ⟨.block, rfl, .ordinary rfl, .cons ?_ .empty,
    Bindings.distinct_iff.mp (by rfl), Bindings.fresh_iff.mp (by rfl)⟩
  exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
#print axioms JsProof.Test262.Negative.ResourceErrors.control
end JsProof.Test262.Negative.ResourceErrors
