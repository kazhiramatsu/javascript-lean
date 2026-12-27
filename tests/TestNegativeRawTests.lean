import TestNegativeRaw
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.Negative.RawErrors
#print axioms JsProof.Test262.Negative.RawErrors.literal_iff
#print axioms JsProof.Test262.Negative.RawErrors.Hashbang.valid_iff
#print axioms JsProof.Test262.Negative.RawErrors.strict_iff
#print axioms JsProof.Test262.Negative.RawErrors.Pair.valid_iff
#print axioms JsProof.Test262.Negative.RawErrors.strict_name
#print axioms JsProof.Test262.Negative.RawErrors.lineEnd_iff
#print axioms JsProof.Test262.Negative.RawErrors.FirstLine.suffix
#print axioms JsProof.Test262.Negative.RawErrors.start_iff
#print axioms JsProof.Test262.Negative.RawErrors.literal_marker
#print axioms JsProof.Test262.Negative.RawErrors.inspect_iff
#print axioms JsProof.Test262.Negative.RawErrors.Isolated.firstLine
#print axioms JsProof.Test262.Negative.RawErrors.check
#print axioms JsProof.Test262.Negative.RawErrors.explains
#print axioms JsProof.Test262.Negative.RawErrors.sound
#print axioms JsProof.Test262.Negative.RawErrors.rejects_sound
#print axioms JsProof.Test262.Negative.RawErrors.SyntaxError.excludes
#print axioms JsProof.Test262.Negative.RawErrors.control
example : check "#!node" = none := by rfl
example : check "#!\nthrow \"ok\";" = none := by rfl
example : check "#!/*\nthrow \"ok\";" = none := by rfl
example : check "#!#!!\r\nthrow \"ok\";" = none := by rfl
example : check "/*#!*/" = none := by rfl
example : check "// #!\n1;" = none := by rfl
example : check "#!\n//#!\n" = none := by rfl
example : check "/*\n*/ //#!" = none := by rfl
example : check "#! throw \"ok\";" = none := by rfl
example : check "\"var public = 1;\";" = none := by rfl
example : check "var public=1;" = none := by rfl
example : check "eval=1;" = none := by rfl
example : check "arguments=42;" = none := by rfl
example : check "\"use\\x20strict\";throw \"ok\";var public=1;" = none := by rfl
example : check "'use\\x20strict'; eval=42;" = none := by rfl
example : check "(\"use strict\"); eval=42;" = none := by rfl
example : check "x;\"use strict\"; eval=42;" = none := by rfl
example : check ";\"use strict\"; eval=2;" = none := by rfl
example : check "\"use strict\"; var key=3;" = none := by rfl
example : check "'use strict'\nthrow 'ok';var key=0;" = none := by rfl
example : check "\"other\";throw \"ok\";eval = 42;" = none := by rfl
example : check "\"use strict\"\nin obj;" = none := by rfl
example : check "\"use strict\"\ninstanceof obj;" = none := by rfl
example : check "\"use strict\"\n[\"length\"];" = none := by rfl
example : check "\"use strict\"\n+\"\";eval=1;" = none := by rfl
example : check "if (false) { \"use strict\"; eval=42; }" = none := by rfl
example : check "$DONOTEVALUATE(); \"use strict\"; eval=1;" = none := by rfl
example : check "const bang = \"#!\";" = none := by rfl
example : SyntaxError " #!\n" := rejects_sound (by rfl)
example : SyntaxError "\t#!\n" := rejects_sound (by rfl)
example : SyntaxError "\n#!\n" := rejects_sound (by rfl)
example : SyntaxError "/*x*/#!\n" := rejects_sound (by rfl)
example : SyntaxError ";#!" := rejects_sound (by rfl)
example : SyntaxError "#!\n#!" := rejects_sound (by rfl)
example : SyntaxError "#!a\n#!" := rejects_sound (by rfl)
example : SyntaxError "#!x\r#!" := rejects_sound (by rfl)
example : SyntaxError "#!x #!" := rejects_sound (by rfl)
example : SyntaxError "#!x #!" := rejects_sound (by rfl)
example : SyntaxError "//#\n#!" := rejects_sound (by rfl)
example : SyntaxError "\\043!" := rejects_sound (by rfl)
example : SyntaxError "#\\041" := rejects_sound (by rfl)
example : SyntaxError "#\\x21" := rejects_sound (by rfl)
example : SyntaxError "\\x23!" := rejects_sound (by rfl)
example : SyntaxError "\\u0023!" := rejects_sound (by rfl)
example : SyntaxError "\\u{23}!" := rejects_sound (by rfl)
example : SyntaxError "#\\u0021" := rejects_sound (by rfl)
example : SyntaxError "#\\u{21}" := rejects_sound (by rfl)
example : SyntaxError "\\u{23}\\u0021" := rejects_sound (by rfl)
example : SyntaxError "\"use strict\"\n#!" := rejects_sound (by rfl)
example : SyntaxError "'other';#!" := rejects_sound (by rfl)
example : SyntaxError "\"use strict\"; eval=1;" := rejects_sound (by rfl)
example : SyntaxError "'use strict'\nthrow 'x';var public=1;" := rejects_sound (by rfl)
example : SyntaxError "\"before\";\"use strict\";\"other\";throw \"x\";eval=42;" := rejects_sound (by rfl)
example : SyntaxError "'use strict';'use strict';arguments=0;" := rejects_sound (by rfl)
example : SyntaxError "#!x\n\"use strict\";eval=2;" := rejects_sound (by rfl)
example : SyntaxError "\"use strict\";throw \"x\";var \\u0070ublic=4;" := rejects_sound (by rfl)
example : SyntaxError "#!/*\nthrow \"x\";bare words\n*/" := rejects_sound (by rfl)
example : check " #! bad tail" = none := by rfl
example : check "\\u0023" = none := by rfl
example : check "/*" = none := by rfl
example : check "\"use strict\";eval=1; not part of grammar" = none := by rfl
example : check "#\\u0058" = none := by rfl
example : check "#!x\nthrow \"x\"; any\nwords */" = none := by rfl
example : check " #!" = some (.hashbang ⟨1, .literal, .literal⟩) := by rfl
example : ¬ SyntaxError "#!node" :=
  control (q := .hashbang ⟨0, .literal, .literal⟩) (by rfl) ⟨rfl, rfl, rfl⟩
example : ¬ SyntaxError "eval=1;" :=
  control (q := .name [] ⟨.write, ⟨"eval", false⟩⟩) (by rfl)
    ⟨by rfl, fun h => (nomatch h), fun h => (nomatch h)⟩
end JsProof.Test262.Negative.RawErrors
