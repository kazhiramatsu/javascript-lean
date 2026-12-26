import TestNegativeUnicodeSets
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace JsProof.Test262.Negative.UnicodeSets
#print axioms JsProof.Test262.Negative.UnicodeSets.has_iff
#print axioms JsProof.Test262.Negative.UnicodeSets.allowed_iff
#print axioms JsProof.Test262.Negative.UnicodeSets.nonbinary
#print axioms JsProof.Test262.Negative.UnicodeSets.string_site
#print axioms JsProof.Test262.Negative.UnicodeSets.permitted_iff
#print axioms JsProof.Test262.Negative.UnicodeSets.recognize_sound
#print axioms JsProof.Test262.Negative.UnicodeSets.Isolated.pattern
#print axioms JsProof.Test262.Negative.UnicodeSets.check
#print axioms JsProof.Test262.Negative.UnicodeSets.explains
#print axioms JsProof.Test262.Negative.UnicodeSets.sound
#print axioms JsProof.Test262.Negative.UnicodeSets.rejects_sound
#print axioms JsProof.Test262.Negative.UnicodeSets.rejects_both
#print axioms JsProof.Test262.Negative.UnicodeSets.SyntaxError.excludes
example : check false "/\\p{Letter}/u;" = none := by rfl
example : check true "/\\p{Letter}/u;" = none := by rfl
example : check false "/\\P{Letter}/v;" = none := by rfl
example : check true "/\\P{Letter}/v;" = none := by rfl
example : check false "/\\p{C}/u;" = none := by rfl
example : check true "/\\p{C}/u;" = none := by rfl
example : check false "/\\p{Uppercase_Letter}/u;" = none := by rfl
example : check true "/\\p{Uppercase_Letter}/u;" = none := by rfl
example : check false "/\\p{ASCII}/u;" = none := by rfl
example : check true "/\\p{ASCII}/u;" = none := by rfl
example : check false "/\\p{gc=Uppercase_Letter}/u;" = none := by rfl
example : check true "/\\p{gc=Uppercase_Letter}/u;" = none := by rfl
example : check false "/\\p{General_Category=Lu}/u;" = none := by rfl
example : check true "/\\p{General_Category=Lu}/u;" = none := by rfl
example : check false "/\\p{Script=Adlam}/u;" = none := by rfl
example : check true "/\\p{Script=Adlam}/u;" = none := by rfl
example : check false "/\\p{sc=Latn}/v;" = none := by rfl
example : check true "/\\p{sc=Latn}/v;" = none := by rfl
example : check false "/\\P{Script_Extensions=Cyrillic}/gu;" = none := by rfl
example : check true "/\\P{Script_Extensions=Cyrillic}/gu;" = none := by rfl
example : check false "/\\p{scx=Hira}/u;" = none := by rfl
example : check true "/\\p{scx=Hira}/u;" = none := by rfl
example : check false "/\\P{Cn}/u;" = none := by rfl
example : check true "/\\P{Cn}/u;" = none := by rfl
example : check false "/\\P{Hex}/u;" = none := by rfl
example : check true "/\\P{Hex}/u;" = none := by rfl
example : check false "/\\p{Basic_Emoji}/v;" = none := by rfl
example : check true "/\\p{Basic_Emoji}/v;" = none := by rfl
example : check false "/[\\p{RGI_Emoji}]/v;" = none := by rfl
example : check true "/[\\p{RGI_Emoji}]/v;" = none := by rfl
example : check false "/[\\p{ASCII_Hex_Digit}]/u;" = none := by rfl
example : check true "/[\\p{ASCII_Hex_Digit}]/u;" = none := by rfl
example : check false "/[^\\p{L}]/v;" = none := by rfl
example : check true "/[^\\p{L}]/v;" = none := by rfl
example : check false "/[^\\P{L}]/v;" = none := by rfl
example : check true "/[^\\P{L}]/v;" = none := by rfl
example : check false "/[\\p{Hex}-]/u;" = none := by rfl
example : check true "/[\\p{Hex}-]/u;" = none := by rfl
example : check false "/[-\\p{Hex}]/u;" = none := by rfl
example : check true "/[-\\p{Hex}]/u;" = none := by rfl
example : check false "/[\\p{Hex}]/u;" = none := by rfl
example : check true "/[\\p{Hex}]/u;" = none := by rfl
example : check false "/[\\p{Letter}--\\p{Lowercase}]/v;" = none := by rfl
example : check true "/[\\p{Letter}--\\p{Lowercase}]/v;" = none := by rfl
example : check false "/[\\p{Lowercase}&&\\p{ASCII}]/v;" = none := by rfl
example : check true "/[\\p{Lowercase}&&\\p{ASCII}]/v;" = none := by rfl
example : check false "/[^^]/v;" = none := by rfl
example : check true "/[^^]/v;" = none := by rfl
example : check false "/[^]/v;" = none := by rfl
example : check true "/[^]/v;" = none := by rfl
example : check false "/[]/v;" = none := by rfl
example : check true "/[]/v;" = none := by rfl
example : check false "/[&]/v;" = none := by rfl
example : check true "/[&]/v;" = none := by rfl
example : check false "/[\\-]/v;" = none := by rfl
example : check true "/[\\-]/v;" = none := by rfl
example : check false "/[\\{]/v;" = none := by rfl
example : check true "/[\\{]/v;" = none := by rfl
example : check false "/[\\[]/v;" = none := by rfl
example : check true "/[\\[]/v;" = none := by rfl
example : check false "/[[a]]/v;" = none := by rfl
example : check true "/[[a]]/v;" = none := by rfl
example : check false "/[a-z]/v;" = none := by rfl
example : check true "/[a-z]/v;" = none := by rfl
example : check false "/[\\p{ASCII}a-z]/v;" = none := by rfl
example : check true "/[\\p{ASCII}a-z]/v;" = none := by rfl
example : check false "/\\p{L}\\p{N}/u;" = none := by rfl
example : check true "/\\p{L}\\p{N}/u;" = none := by rfl
example : check false "/\\p{L}{2}/u;" = none := by rfl
example : check true "/\\p{L}{2}/u;" = none := by rfl
example : check false "/\\p{L}*/v;" = none := by rfl
example : check true "/\\p{L}*/v;" = none := by rfl
example : check false "/\\p{L}+/u;" = none := by rfl
example : check true "/\\p{L}+/u;" = none := by rfl
example : check false "/\\p{L}|\\p{N}/u;" = none := by rfl
example : check true "/\\p{L}|\\p{N}/u;" = none := by rfl
example : check false "/\\\\p{2}/u;" = none := by rfl
example : check true "/\\\\p{2}/u;" = none := by rfl
example : check false "/\\\\p{1,}/v;" = none := by rfl
example : check true "/\\\\p{1,}/v;" = none := by rfl
example : check false "/\\p{gc=nonsense}/;" = none := by rfl
example : check true "/\\p{gc=nonsense}/;" = none := by rfl
example : check false "/[&&]/u;" = none := by rfl
example : check true "/[&&]/u;" = none := by rfl
example : check false "/\\p/;" = none := by rfl
example : check true "/\\p/;" = none := by rfl
example : check false "/[|]/u;" = none := by rfl
example : check true "/[|]/u;" = none := by rfl
example : check false "/[-]/u;" = none := by rfl
example : check true "/[-]/u;" = none := by rfl
example : check false "/[/]/u;" = none := by rfl
example : check true "/[/]/u;" = none := by rfl
example : check false "/\\p{foo}/i;" = none := by rfl
example : check true "/\\p{foo}/i;" = none := by rfl
example : check false "/\\p{Lu}/u.test(x);" = none := by rfl
example : check true "/\\p{Lu}/u.test(x);" = none := by rfl
example : check false "/\\p{sc=Grek}/u; // comment" = none := by rfl
example : check true "/\\p{sc=Grek}/u; // comment" = none := by rfl
example : check false "/* /\\p{Foo}/u */0;" = none := by rfl
example : check true "/* /\\p{Foo}/u */0;" = none := by rfl
example : SyntaxError false "/\\p/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\p/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\P}/v;" := rejects_sound (by rfl)
example : SyntaxError true "/\\P}/v;" := rejects_sound (by rfl)
example : SyntaxError false "/\\p{/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\p{/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\PL/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\PL/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\P{}/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\P{}/u;" := rejects_sound (by rfl)
example : SyntaxError false "/[\\P{invalid}]/v;" := rejects_sound (by rfl)
example : SyntaxError true "/[\\P{invalid}]/v;" := rejects_sound (by rfl)
example : SyntaxError false "/\\p{ Lowercase }/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\p{ Lowercase }/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\p{ASCII=T}/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\p{ASCII=T}/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\P{ASCII=No}/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\P{ASCII=No}/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\p{ascii}/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\p{ascii}/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\p{InAdlam}/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\p{InAdlam}/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\P{IsScript=Latin}/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\P{IsScript=Latin}/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\p{Script}/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\p{Script}/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\p{General_Category}/v;" := rejects_sound (by rfl)
example : SyntaxError true "/\\p{General_Category}/v;" := rejects_sound (by rfl)
example : SyntaxError false "/\\p{Block=Adlam}/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\p{Block=Adlam}/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\p{Line_Break=Alphabetic}/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\p{Line_Break=Alphabetic}/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\p{Script_Extensions=}/v;" := rejects_sound (by rfl)
example : SyntaxError true "/\\p{Script_Extensions=}/v;" := rejects_sound (by rfl)
example : SyntaxError false "/\\p{gc=uppercaseletter}/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\p{gc=uppercaseletter}/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\p{gc=}/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\p{gc=}/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\P{gc=UNKNOWN}/v;" := rejects_sound (by rfl)
example : SyntaxError true "/\\P{gc=UNKNOWN}/v;" := rejects_sound (by rfl)
example : SyntaxError false "/\\P{gc=Lu=Ll}/v;" := rejects_sound (by rfl)
example : SyntaxError true "/\\P{gc=Lu=Ll}/v;" := rejects_sound (by rfl)
example : SyntaxError false "/\\p{RGI_Emoji}/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\p{RGI_Emoji}/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\P{RGI_Emoji}/v;" := rejects_sound (by rfl)
example : SyntaxError true "/\\P{RGI_Emoji}/v;" := rejects_sound (by rfl)
example : SyntaxError false "/[^\\p{RGI_Emoji}]/v;" := rejects_sound (by rfl)
example : SyntaxError true "/[^\\p{RGI_Emoji}]/v;" := rejects_sound (by rfl)
example : SyntaxError false "/[^\\P{RGI_Emoji}]/v;" := rejects_sound (by rfl)
example : SyntaxError true "/[^\\P{RGI_Emoji}]/v;" := rejects_sound (by rfl)
example : SyntaxError false "/\\p{Basic_Emoji}/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\p{Basic_Emoji}/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\P{Basic_Emoji}/v;" := rejects_sound (by rfl)
example : SyntaxError true "/\\P{Basic_Emoji}/v;" := rejects_sound (by rfl)
example : SyntaxError false "/[^\\p{Basic_Emoji}]/v;" := rejects_sound (by rfl)
example : SyntaxError true "/[^\\p{Basic_Emoji}]/v;" := rejects_sound (by rfl)
example : SyntaxError false "/[\\p{Hex}-a]/u;" := rejects_sound (by rfl)
example : SyntaxError true "/[\\p{Hex}-a]/u;" := rejects_sound (by rfl)
example : SyntaxError false "/[a-\\p{Hex}]/u;" := rejects_sound (by rfl)
example : SyntaxError true "/[a-\\p{Hex}]/u;" := rejects_sound (by rfl)
example : SyntaxError false "/[\\uFFFF-\\p{Hex}]/u;" := rejects_sound (by rfl)
example : SyntaxError true "/[\\uFFFF-\\p{Hex}]/u;" := rejects_sound (by rfl)
example : SyntaxError false "/[\\P{Hex}-\\u1234]/u;" := rejects_sound (by rfl)
example : SyntaxError true "/[\\P{Hex}-\\u1234]/u;" := rejects_sound (by rfl)
example : SyntaxError false "/[--\\p{Hex}]/u;" := rejects_sound (by rfl)
example : SyntaxError true "/[--\\p{Hex}]/u;" := rejects_sound (by rfl)
example : SyntaxError false "/[\\p{Hex}--]/u;" := rejects_sound (by rfl)
example : SyntaxError true "/[\\p{Hex}--]/u;" := rejects_sound (by rfl)
example : SyntaxError false "/[[]/v;" := rejects_sound (by rfl)
example : SyntaxError true "/[[]/v;" := rejects_sound (by rfl)
example : SyntaxError false "/[(]/v;" := rejects_sound (by rfl)
example : SyntaxError true "/[(]/v;" := rejects_sound (by rfl)
example : SyntaxError false "/[/]/v;" := rejects_sound (by rfl)
example : SyntaxError true "/[/]/v;" := rejects_sound (by rfl)
example : SyntaxError false "/[^^^]/v;" := rejects_sound (by rfl)
example : SyntaxError true "/[^^^]/v;" := rejects_sound (by rfl)
example : SyntaxError false "/[_^^]/v;" := rejects_sound (by rfl)
example : SyntaxError true "/[_^^]/v;" := rejects_sound (by rfl)
example : SyntaxError false "/[&&]/v;" := rejects_sound (by rfl)
example : SyntaxError true "/[&&]/v;" := rejects_sound (by rfl)
example : SyntaxError false "/[--]/v;" := rejects_sound (by rfl)
example : SyntaxError true "/[--]/v;" := rejects_sound (by rfl)
example : SyntaxError false "/[**]/v;" := rejects_sound (by rfl)
example : SyntaxError true "/[**]/v;" := rejects_sound (by rfl)
example : SyntaxError false "/[|]/v;" := rejects_sound (by rfl)
example : SyntaxError true "/[|]/v;" := rejects_sound (by rfl)
example : SyntaxError false "/\\\\p{abc}/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\\\p{abc}/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\\\P{Script=Latn}/u;" := rejects_sound (by rfl)
example : SyntaxError true "/\\\\P{Script=Latn}/u;" := rejects_sound (by rfl)
example : SyntaxError false "/\\\\p{gc=Lu}/v;" := rejects_sound (by rfl)
example : SyntaxError true "/\\\\p{gc=Lu}/v;" := rejects_sound (by rfl)
example : check false "/\\p{Script=NoSuchScript}/u;" = none := by rfl
example : check false "/\\p{scx=X}/v;" = none := by rfl
example : check false "/\\p{L}++/u;" = none := by rfl
example : check false "/\\p{X}/uv;" = none := by rfl
example : check false "/\\P{RGI_Emoji}/vv;" = none := by rfl
example : check false "/\\p{Foo}/u.test(\"foo\");" = none := by rfl
example : check false "const r=/\\p{Foo}/u;" = none := by rfl
example : check false "/[\\p{Foo}a]/u;" = none := by rfl
example : check false "/[[\\p{invalid}]]/v;" = none := by rfl
example : check false "/\\p{gc=Lu/u;" = none := by rfl
example : check false "x / y / z;" = none := by rfl
example : ¬ SyntaxError false "/\\p{RGI_Emoji}/v;" :=
  control (claim := .property ⟨true,false,false⟩ (.lone "RGI_Emoji")) (by rfl)
    (permitted_iff.mp (by rfl))
example : ¬ SyntaxError true "/[^^]/v;" :=
  control (claim := .single '^') (by rfl) (permitted_iff.mp (by rfl))
#print axioms JsProof.Test262.Negative.UnicodeSets.control
end JsProof.Test262.Negative.UnicodeSets
