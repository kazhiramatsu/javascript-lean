import TestNegativeStrings
set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
namespace JsProof.Test262.Negative.Strings
#print axioms JsProof.Test262.Negative.Strings.check
#print axioms JsProof.Test262.Negative.Strings.decode_iff
#print axioms JsProof.Test262.Negative.Strings.sound
#print axioms JsProof.Test262.Negative.Strings.rejects_sound
#print axioms JsProof.Test262.Negative.Strings.both
#print axioms JsProof.Test262.Negative.Strings.rejects_both
#print axioms JsProof.Test262.Negative.Strings.SyntaxError.excludes
example : check false "\"\\0\";" = none := by rfl
example : check true "\"\\0\";" = none := by rfl
example : check false "\"\\0a\";" = none := by rfl
example : check true "\"\\0a\";" = none := by rfl
example : check false "\"\\\\1\";" = none := by rfl
example : check true "\"\\\\1\";" = none := by rfl
example : check false "\"\\\\x0\";" = none := by rfl
example : check true "\"\\\\x0\";" = none := by rfl
example : check false "\"\\\\u{110000}\";" = none := by rfl
example : check true "\"\\\\u{110000}\";" = none := by rfl
example : check false "\"\\x0FA\";" = none := by rfl
example : check true "\"\\x0FA\";" = none := by rfl
example : check false "\"\\u00000\";" = none := by rfl
example : check true "\"\\u00000\";" = none := by rfl
example : check false "\"\\uD800\";" = none := by rfl
example : check true "\"\\uD800\";" = none := by rfl
example : check false "\"\\u{DFFF}\";" = none := by rfl
example : check true "\"\\u{DFFF}\";" = none := by rfl
example : check false "\"\\u{0010FFFF}\";" = none := by rfl
example : check true "\"\\u{0010FFFF}\";" = none := by rfl
example : check false "\"\\u{000000061}\";" = none := by rfl
example : check true "\"\\u{000000061}\";" = none := by rfl
example : check false "\"a\\\nb\";" = none := by rfl
example : check true "\"a\\\nb\";" = none := by rfl
example : check false "\"a b\";" = none := by rfl
example : check true "\"a b\";" = none := by rfl
example : check false "\"a b\";" = none := by rfl
example : check true "\"a b\";" = none := by rfl
example : check false "'\\'';" = none := by rfl
example : check true "'\\'';" = none := by rfl
example : check false "\"\\\"\";" = none := by rfl
example : check true "\"\\\"\";" = none := by rfl
example : check false "\"\\\\\";" = none := by rfl
example : check true "\"\\\\\";" = none := by rfl
example : check false "`\\0`;" = none := by rfl
example : check true "`\\0`;" = none := by rfl
example : check false "`\\u{1F4A9}`;" = none := by rfl
example : check true "`\\u{1F4A9}`;" = none := by rfl
example : check false "`line\nbreak`;" = none := by rfl
example : check true "`line\nbreak`;" = none := by rfl
example : check false "`\\\\8`;" = none := by rfl
example : check true "`\\\\8`;" = none := by rfl
example : check false "tag`\\8`;" = none := by rfl
example : check true "tag`\\8`;" = none := by rfl
example : check false "obj.tag`\\x0G`;" = none := by rfl
example : check true "obj.tag`\\x0G`;" = none := by rfl
example : check false "String.raw`\\u{110000}`;" = none := by rfl
example : check true "String.raw`\\u{110000}`;" = none := by rfl
example : check false "tag`\\u{1_2}${1}`;" = none := by rfl
example : check true "tag`\\u{1_2}${1}`;" = none := by rfl
example : check false "/*`\\8`*/ \"safe\";" = none := by rfl
example : check true "/*`\\8`*/ \"safe\";" = none := by rfl
example : check false "/*/ `\\xG` */ \"\\x12\";" = none := by rfl
example : check true "/*/ `\\xG` */ \"\\x12\";" = none := by rfl
example : check false "// hidden\r\n\"safe\";" = none := by rfl
example : check true "// hidden\r\n\"safe\";" = none := by rfl
example : check false "// note tag`\\8`;" = none := by rfl
example : check true "// note tag`\\8`;" = none := by rfl
example : check false "/*∉≤*/ \"ok\";" = none := by rfl
example : check true "/*∉≤*/ \"ok\";" = none := by rfl
example : check false "function f(){ \"\\0\"; \"use strict\"; }" = none := by rfl
example : check true "function f(){ \"\\0\"; \"use strict\"; }" = none := by rfl
example : check false "(function(){ \"\\\\1\"; \"use strict\"; });" = none := by rfl
example : check true "(function(){ \"\\\\1\"; \"use strict\"; });" = none := by rfl
example : check false "\"\\1\";" = none := by rfl
example : SyntaxError true "\"\\1\";" := rejects_sound (by rfl)
example : check false "'\\8';" = none := by rfl
example : SyntaxError true "'\\8';" := rejects_sound (by rfl)
example : check false "\"\\9\";" = none := by rfl
example : SyntaxError true "\"\\9\";" := rejects_sound (by rfl)
example : check false "\"\\08\";" = none := by rfl
example : SyntaxError true "\"\\08\";" := rejects_sound (by rfl)
example : check false "\"\\00\";" = none := by rfl
example : SyntaxError true "\"\\00\";" := rejects_sound (by rfl)
example : check false "\"a\\052\";" = none := by rfl
example : SyntaxError true "\"a\\052\";" := rejects_sound (by rfl)
example : SyntaxError false "\"\\u\";" := rejects_sound (by rfl)
example : SyntaxError true "\"\\u\";" := rejects_sound (by rfl)
example : SyntaxError false "\"\\u00\";" := rejects_sound (by rfl)
example : SyntaxError true "\"\\u00\";" := rejects_sound (by rfl)
example : SyntaxError false "\"\\u000X\";" := rejects_sound (by rfl)
example : SyntaxError true "\"\\u000X\";" := rejects_sound (by rfl)
example : SyntaxError false "'\\u{}';" := rejects_sound (by rfl)
example : SyntaxError true "'\\u{}';" := rejects_sound (by rfl)
example : SyntaxError false "\"\\x1\";" := rejects_sound (by rfl)
example : SyntaxError true "\"\\x1\";" := rejects_sound (by rfl)
example : SyntaxError false "\"\\u{110000}\";" := rejects_sound (by rfl)
example : SyntaxError true "\"\\u{110000}\";" := rejects_sound (by rfl)
example : SyntaxError false "\"\\u{1_2}\";" := rejects_sound (by rfl)
example : SyntaxError true "\"\\u{1_2}\";" := rejects_sound (by rfl)
example : SyntaxError false "\"\\u{abc\";" := rejects_sound (by rfl)
example : SyntaxError true "\"\\u{abc\";" := rejects_sound (by rfl)
example : SyntaxError false "\"unterminated" := rejects_sound (by rfl)
example : SyntaxError true "\"unterminated" := rejects_sound (by rfl)
example : SyntaxError false "'a\n'" := rejects_sound (by rfl)
example : SyntaxError true "'a\n'" := rejects_sound (by rfl)
example : SyntaxError false "'''" := rejects_sound (by rfl)
example : SyntaxError true "'''" := rejects_sound (by rfl)
example : SyntaxError false "\"\"\"" := rejects_sound (by rfl)
example : SyntaxError true "\"\"\"" := rejects_sound (by rfl)
example : SyntaxError false "\"\\\"" := rejects_sound (by rfl)
example : SyntaxError true "\"\\\"" := rejects_sound (by rfl)
example : SyntaxError false "`\\8`;" := rejects_sound (by rfl)
example : SyntaxError true "`\\8`;" := rejects_sound (by rfl)
example : SyntaxError false "`\\00`;" := rejects_sound (by rfl)
example : SyntaxError true "`\\00`;" := rejects_sound (by rfl)
example : SyntaxError false "`\\x0G`;" := rejects_sound (by rfl)
example : SyntaxError true "`\\x0G`;" := rejects_sound (by rfl)
example : SyntaxError false "`\\u{0`;" := rejects_sound (by rfl)
example : SyntaxError true "`\\u{0`;" := rejects_sound (by rfl)
example : SyntaxError false "`\\u{110000}`;" := rejects_sound (by rfl)
example : SyntaxError true "`\\u{110000}`;" := rejects_sound (by rfl)
example : SyntaxError false "`\\u{10FFFFF}${'x'}tail`;" := rejects_sound (by rfl)
example : SyntaxError true "`\\u{10FFFFF}${'x'}tail`;" := rejects_sound (by rfl)
example : SyntaxError false "/*≠∉≤*/ `\\u{1_1}`;" := rejects_sound (by rfl)
example : SyntaxError true "/*≠∉≤*/ `\\u{1_1}`;" := rejects_sound (by rfl)
example : SyntaxError false "function f(){ \"\\1\"; \"use strict\"; }" := rejects_sound (by rfl)
example : SyntaxError true "function f(){ \"\\1\"; \"use strict\"; }" := rejects_sound (by rfl)
example : SyntaxError false "function g(){ \"\\8\"; 'use strict'; }" := rejects_sound (by rfl)
example : SyntaxError true "function g(){ \"\\8\"; 'use strict'; }" := rejects_sound (by rfl)
example : SyntaxError false "(function(){ \"a: \\052\"; \"use strict\"; });" := rejects_sound (by rfl)
example : SyntaxError true "(function(){ \"a: \\052\"; \"use strict\"; });" := rejects_sound (by rfl)
example : check false "\"\\u1\";next();" = none := by rfl
example : check false "\"\\u1\"; /*" = none := by rfl
example : check false "0, `\\8`;" = none := by rfl
example : check false "new tag`\\u{110000}`;" = none := by rfl
example : check false "function f(){ \"\\8\"; \"use\\x20strict\"; }" = none := by rfl
example : check false "function f(){ \"\\8\"; 0; \"use strict\"; }" = none := by rfl
example : check false "function f() { (\"\\8\"); \"use strict\"; }" = none := by rfl
example : check false "function f(){ `\\8`; \"use strict\"; }" = none := by rfl
example : check false "`${x}\\8`;" = none := by rfl
example : check false "`\\\\`;" = none := by rfl
example : check false "/* unclosed `\\8`;" = none := by rfl
example : check false "\"\\\n\";" = none := by rfl
example : check false "\"\\\r\";" = none := by rfl
example : ¬ SyntaxError false "\"\\8\";" :=
  JsProof.Test262.Negative.Strings.control (claim := ⟨.quoted, .numericEscape⟩)
    (by rfl) (.numeric rfl)
#print axioms JsProof.Test262.Negative.Strings.control
end JsProof.Test262.Negative.Strings
