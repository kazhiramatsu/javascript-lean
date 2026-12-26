import TestNegativeControls

set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace JsProof.Test262.Negative

-- Positive controls compiled independently as Scripts by synthetic.mjs.
example : check false "(0 && 1) ?? true;" = none := by rfl
example : check true "(0 && 1) ?? true;" = none := by rfl
example : check false "0 ?? (1 || 2);" = none := by rfl
example : check true "0 ?? (1 || 2);" = none := by rfl
example : check false "(true ?? 1) && 2;" = none := by rfl
example : check true "(true ?? 1) && 2;" = none := by rfl
example : check false "0 || (1 ?? 2);" = none := by rfl
example : check true "0 || (1 ?? 2);" = none := by rfl
example : check false "0 ?? 1 ?? false;" = none := by rfl
example : check true "0 ?? 1 ?? false;" = none := by rfl
example : check false "0 && 1 || 2;" = none := by rfl
example : check true "0 && 1 || 2;" = none := by rfl
example : check false "(-3) ** 2;" = none := by rfl
example : check true "(-3) ** 2;" = none := by rfl
example : check false "1 ** -2;" = none := by rfl
example : check true "1 ** -2;" = none := by rfl
example : check false "x ??= 2;" = none := by rfl
example : check true "x ??= 2;" = none := by rfl
example : check false "x.y ||= 1;" = none := by rfl
example : check true "x.y ||= 1;" = none := by rfl
example : check false "x &&= 0;" = none := by rfl
example : check true "x &&= 0;" = none := by rfl
example : check false "/* bad 0 ?? 1 && 2; */ 0 ?? 1;" = none := by rfl
example : check true "/* bad 0 ?? 1 && 2; */ 0 ?? 1;" = none := by rfl
example : check false " // 0 ?? 1 && 2;\r\n0 ?? 1;" = none := by rfl
example : check true " // 0 ?? 1 && 2;\r\n0 ?? 1;" = none := by rfl
example : check false "\"0 ?? 1 && 2;\";" = none := by rfl
example : check true "\"0 ?? 1 && 2;\";" = none := by rfl
example : check false "/0 ?? 1 && 2/;" = none := by rfl
example : check true "/0 ?? 1 && 2/;" = none := by rfl
example : check false "function f(){return\n0 ?? (1 && 2);}" = none := by rfl
example : check true "function f(){return\n0 ?? (1 && 2);}" = none := by rfl
example : check false "/*/ 1 ?? 2 && 3; */ (0 && 1) ?? 2;" = none := by rfl
example : check true "/*/ 1 ?? 2 && 3; */ (0 && 1) ?? 2;" = none := by rfl
example : check false "0 /* x */ ?? (1 && 2);" = none := by rfl
example : check true "0 /* x */ ?? (1 && 2);" = none := by rfl
example : check false "0 ?? (1 && 2); // 0 ?? 1 && 2;" = none := by rfl
example : check true "0 ?? (1 && 2); // 0 ?? 1 && 2;" = none := by rfl
example : check false "0 ?? (1 && 2); /* 0 ?? 1 && 2; */" = none := by rfl
example : check true "0 ?? (1 && 2); /* 0 ?? 1 && 2; */" = none := by rfl
example : check false "//  (0 && 1) ?? true;" = none := by rfl
example : check true "//  (0 && 1) ?? true;" = none := by rfl

-- The exact same bytes with and without the synthetic directive.
example : check false "arguments ||= 4;" = none := by rfl
example : SyntaxError true "arguments ||= 4;" := sound (reason := .invalidAssignment) (by rfl)
example : check false "eval &&= 3;" = none := by rfl
example : SyntaxError true "eval &&= 3;" := sound (reason := .invalidAssignment) (by rfl)

-- Explicit violations.
example : SyntaxError false "1 ?? 2 && false;" := sound (reason := .mixedLogical) (by rfl)
example : SyntaxError true "1 ?? 2 && false;" := sound (reason := .mixedLogical) (by rfl)
example : SyntaxError false "false || 2 ?? 3;" := sound (reason := .mixedLogical) (by rfl)
example : SyntaxError true "false || 2 ?? 3;" := sound (reason := .mixedLogical) (by rfl)
example : SyntaxError false "/* star **/ $DONOTEVALUATE();\r\n0 && 1 ?? true; // trailing" := sound (reason := .mixedLogical) (by rfl)
example : SyntaxError true "/* star **/ $DONOTEVALUATE();\r\n0 && 1 ?? true; // trailing" := sound (reason := .mixedLogical) (by rfl)
example : SyntaxError false "null ?? 1 ?? 2 || true;" := sound (reason := .mixedLogical) (by rfl)
example : SyntaxError true "null ?? 1 ?? 2 || true;" := sound (reason := .mixedLogical) (by rfl)
example : SyntaxError false "typeof 0**1;" := sound (reason := .unaryExponent) (by rfl)
example : SyntaxError true "typeof 0**1;" := sound (reason := .unaryExponent) (by rfl)
example : SyntaxError false "delete obj.prop ** 1;" := sound (reason := .unaryExponent) (by rfl)
example : SyntaxError true "delete obj.prop ** 1;" := sound (reason := .unaryExponent) (by rfl)
example : SyntaxError false "!1 ** 2;" := sound (reason := .unaryExponent) (by rfl)
example : SyntaxError true "!1 ** 2;" := sound (reason := .unaryExponent) (by rfl)
example : SyntaxError false "0 &&= 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "0 &&= 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "function foo() {} foo() ??= 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "function foo() {} foo() ??= 1;" := sound (reason := .invalidAssignment) (by rfl)

-- Unsupported, malformed and ambiguous inputs must not manufacture a proof.
example : check false "" = none := by rfl
example : check false "/" = none := by rfl
example : check false "/*/" = none := by rfl
example : check false "0 && ?? 1;" = none := by rfl
example : check false "0 ?? 1 && 2" = none := by rfl
example : check false "0 ?? 1 && 2; /*" = none := by rfl
example : check false "0 ?? 1 && 2; x;" = none := by rfl
example : check false "0 ?? 1 && 2; " = none := by rfl
example : check false "0??1/**/&&2;" = none := by rfl
example : check false "0??1\n&&2;" = none := by rfl
example : check false "0 ??= 1 && 2;" = none := by rfl
example : check false "0 ?? 1 &&= 2;" = none := by rfl
example : check false "0??= 1.0;" = none := by rfl
example : check false "0Xx && 0 ?? 1;" = none := by rfl
example : check false "typeof1 ** 2;" = none := by rfl
example : check false "++1 ** 2;" = none := by rfl
example : check false "1***2;" = none := by rfl
example : check false "1**=2;" = none := by rfl
example : check false "1 ??&& 2;" = none := by rfl
example : check false "falseX ?? 1 && 2;" = none := by rfl

example : ¬ SyntaxError true "(0 && 1) ?? true;" :=
  JsProof.Test262.Negative.control (shape := .chain [.nullish]) (by rfl) (.chain (.coalescing .first))
example : ¬ SyntaxError false "(-3) ** 2;" :=
  JsProof.Test262.Negative.control (shape := .power .update) (by rfl) .power
example : ¬ SyntaxError false "arguments ||= 4;" :=
  JsProof.Test262.Negative.control (shape := .logicalAssignment .restricted) (by rfl) (.assignment rfl)

end JsProof.Test262.Negative

#print axioms JsProof.Test262.Negative.violation_sound
#print axioms JsProof.Test262.Negative.explains
#print axioms JsProof.Test262.Negative.Isolated.unique
