import Test262RegExpShield
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpShield.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "assert(delete Array.prototype.concat);\nfor (let j = 0; j < 1; ++j) {\n  Object.defineProperty(Array.prototype, j, {\n    get: function() { throw new Test262Error(j + \"g\"); },\n    set: function(j) { throw new Test262Error(j + \"s\"); },\n  });\n}\nvar word = \"xy\";\nassert.sameValue(/(x)/[Symbol.replace](word, \"$1$&\"), \"xxy\");\nvar fn = function() { return \"Z\"; };\nassert.sameValue(/y/[Symbol.replace](word, fn), \"xZ\");" = false := by kernel_rfl

theorem excluded_loop_var : accepted "assert(delete Array.prototype.concat);\nfor (var j = 0; j < 1; ++j) {\n  Object.defineProperty(Array.prototype, j, {\n    get: function() { throw new Test262Error(j + \"g\"); },\n    set: function(item) { throw new Test262Error(j + \"s\"); },\n  });\n}\nvar word = \"xy\";\nassert.sameValue(/(x)/[Symbol.replace](word, \"$1$&\"), \"xxy\");\nvar fn = function() { return \"Z\"; };\nassert.sameValue(/y/[Symbol.replace](word, fn), \"xZ\");" = false := by kernel_rfl

theorem excluded_different : accepted "assert(delete Array.prototype.concat);\nfor (let j = 0; q < 1; ++j) {\n  Object.defineProperty(Array.prototype, j, {\n    get: function() { throw new Test262Error(j + \"g\"); },\n    set: function(item) { throw new Test262Error(j + \"s\"); },\n  });\n}\nvar word = \"xy\";\nassert.sameValue(/(x)/[Symbol.replace](word, \"$1$&\"), \"xxy\");\nvar fn = function() { return \"Z\"; };\nassert.sameValue(/y/[Symbol.replace](word, fn), \"xZ\");" = false := by kernel_rfl

theorem excluded_slot : accepted "assert(delete Array.prototype.concat);\nfor (let j = 0; j < 1; ++j) {\n  Object.defineProperty(Array.prototype, 0, {\n    get: function() { throw new Test262Error(j + \"g\"); },\n    set: function(item) { throw new Test262Error(j + \"s\"); },\n  });\n}\nvar word = \"xy\";\nassert.sameValue(/(x)/[Symbol.replace](word, \"$1$&\"), \"xxy\");\nvar fn = function() { return \"Z\"; };\nassert.sameValue(/y/[Symbol.replace](word, fn), \"xZ\");" = false := by kernel_rfl

theorem excluded_wrong_symbol : accepted "assert(delete Array.prototype.concat);\nfor (let j = 0; j < 1; ++j) {\n  Object.defineProperty(Array.prototype, j, {\n    get: function() { throw new Test262Error(j + \"g\"); },\n    set: function(item) { throw new Test262Error(j + \"s\"); },\n  });\n}\nvar word = \"xy\";\nassert.sameValue(/(x)/[Symbol.match](word, \"$1$&\"), \"xxy\");\nvar fn = function() { return \"Z\"; };\nassert.sameValue(/y/[Symbol.replace](word, fn), \"xZ\");" = false := by kernel_rfl

theorem excluded_return_line : accepted "assert(delete Array.prototype.concat);\nfor (let j = 0; j < 1; ++j) {\n  Object.defineProperty(Array.prototype, j, {\n    get: function() { throw new Test262Error(j + \"g\"); },\n    set: function(item) { throw new Test262Error(j + \"s\"); },\n  });\n}\nvar word = \"xy\";\nassert.sameValue(/(x)/[Symbol.replace](word, \"$1$&\"), \"xxy\");\nvar fn = function() { return\n\"Z\"; };\nassert.sameValue(/y/[Symbol.replace](word, fn), \"xZ\");" = false := by kernel_rfl

theorem excluded_throw_line : accepted "assert(delete Array.prototype.concat);\nfor (let j = 0; j < 1; ++j) {\n  Object.defineProperty(Array.prototype, j, {\n    get: function() { throw /*\r*/ new Test262Error(j + \"g\"); },\n    set: function(item) { throw new Test262Error(j + \"s\"); },\n  });\n}\nvar word = \"xy\";\nassert.sameValue(/(x)/[Symbol.replace](word, \"$1$&\"), \"xxy\");\nvar fn = function() { return \"Z\"; };\nassert.sameValue(/y/[Symbol.replace](word, fn), \"xZ\");" = false := by kernel_rfl

theorem excluded_postfix : accepted "assert(delete Array.prototype.concat);\nfor (let j = 0; j < 1; j++) {\n  Object.defineProperty(Array.prototype, j, {\n    get: function() { throw new Test262Error(j + \"g\"); },\n    set: function(item) { throw new Test262Error(j + \"s\"); },\n  });\n}\nvar word = \"xy\";\nassert.sameValue(/(x)/[Symbol.replace](word, \"$1$&\"), \"xxy\");\nvar fn = function() { return \"Z\"; };\nassert.sameValue(/y/[Symbol.replace](word, fn), \"xZ\");" = false := by kernel_rfl

theorem excluded_space : accepted "assert(delete Array.prototype.concat);\nfor (let j = 0; j < 1; + +j) {\n  Object.defineProperty(Array.prototype, j, {\n    get: function() { throw new Test262Error(j + \"g\"); },\n    set: function(item) { throw new Test262Error(j + \"s\"); },\n  });\n}\nvar word = \"xy\";\nassert.sameValue(/(x)/[Symbol.replace](word, \"$1$&\"), \"xxy\");\nvar fn = function() { return \"Z\"; };\nassert.sameValue(/y/[Symbol.replace](word, fn), \"xZ\");" = false := by kernel_rfl

theorem excluded_limit : accepted "assert(delete Array.prototype.concat);\nfor (let j = 0; j < 9; ++j) {\n  Object.defineProperty(Array.prototype, j, {\n    get: function() { throw new Test262Error(j + \"g\"); },\n    set: function(item) { throw new Test262Error(j + \"s\"); },\n  });\n}\nvar word = \"xy\";\nassert.sameValue(/(x)/[Symbol.replace](word, \"$1$&\"), \"xxy\");\nvar fn = function() { return \"Z\"; };\nassert.sameValue(/y/[Symbol.replace](word, fn), \"xZ\");" = false := by kernel_rfl

theorem excluded_redeclare : accepted "assert(delete Array.prototype.concat);\nfor (let j = 0; j < 1; ++j) {\n  Object.defineProperty(Array.prototype, j, {\n    get: function() { throw new Test262Error(j + \"g\"); },\n    set: function(item) { throw new Test262Error(j + \"s\"); },\n  });\n}\nvar word = \"xy\";\nassert.sameValue(/(x)/[Symbol.replace](word, \"$1$&\"), \"xxy\");\nvar word = function() { return \"Z\"; };\nassert.sameValue(/y/[Symbol.replace](word, word), \"xZ\");" = false := by kernel_rfl

theorem excluded_global : accepted "assert(delete Array.prototype.concat);\nfor (let j = 0; j < 1; ++j) {\n  Object.defineProperty(Array.prototype, j, {\n    get: function() { throw new Test262Error(j + \"g\"); },\n    set: function(item) { throw new Test262Error(j + \"s\"); },\n  });\n}\nvar Array = \"xy\";\nassert.sameValue(/(x)/[Symbol.replace](Array, \"$1$&\"), \"xxy\");\nvar fn = function() { return \"Z\"; };\nassert.sameValue(/y/[Symbol.replace](Array, fn), \"xZ\");" = false := by kernel_rfl

theorem excluded_duplicate : accepted "assert(delete Array.prototype.push);\nassert(delete Array.prototype.push);\nfor (let j = 0; j < 1; ++j) {\n  Object.defineProperty(Array.prototype, j, {\n    get: function() { throw new Test262Error(j + \"g\"); },\n    set: function(item) { throw new Test262Error(j + \"s\"); },\n  });\n}\nvar word = \"xy\";\nassert.sameValue(/(x)/[Symbol.replace](word, \"$1$&\"), \"xxy\");\nvar fn = function() { return \"Z\"; };\nassert.sameValue(/y/[Symbol.replace](word, fn), \"xZ\");" = false := by kernel_rfl

theorem excluded_unknown : accepted "assert(delete Object.prototype.valueOf);\nfor (let j = 0; j < 1; ++j) {\n  Object.defineProperty(Array.prototype, j, {\n    get: function() { throw new Test262Error(j + \"g\"); },\n    set: function(item) { throw new Test262Error(j + \"s\"); },\n  });\n}\nvar word = \"xy\";\nassert.sameValue(/(x)/[Symbol.replace](word, \"$1$&\"), \"xxy\");\nvar fn = function() { return \"Z\"; };\nassert.sameValue(/y/[Symbol.replace](word, fn), \"xZ\");" = false := by kernel_rfl

theorem excluded_empty : accepted "assert(delete Array.prototype.concat);\nfor (let j = 0; j < 1; ++j) {\n  Object.defineProperty(Array.prototype, j, {\n    get: function() { throw new Test262Error(j + \"g\"); },\n    set: function(item) { throw new Test262Error(j + \"s\"); },\n  });\n}\nvar word = \"xy\";\nassert.sameValue(//[Symbol.replace](word, \"$1$&\"), \"xxy\");\nvar fn = function() { return \"Z\"; };\nassert.sameValue(/y/[Symbol.replace](word, fn), \"xZ\");" = false := by kernel_rfl

theorem excluded_suffix : accepted "assert(delete Array.prototype.concat);\nfor (let j = 0; j < 1; ++j) {\n  Object.defineProperty(Array.prototype, j, {\n    get: function() { throw new Test262Error(j + \"g\"); },\n    set: function(item) { throw new Test262Error(j + \"s\"); },\n  });\n}\nvar word = \"xy\";\nassert.sameValue(/(x)/[Symbol.replace](word, \"$1$&\"), \"xxy\");\nvar fn = function() { return \"Z\"; };\nassert.sameValue(/y/[Symbol.replace](word, fn), \"xZ\"); fn();" = false := by kernel_rfl

end JsProof.Test262.RegExpShield.Boundary

#print axioms JsProof.Test262.RegExpShield.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpShield.Boundary.excluded_loop_var
#print axioms JsProof.Test262.RegExpShield.Boundary.excluded_different
#print axioms JsProof.Test262.RegExpShield.Boundary.excluded_slot
#print axioms JsProof.Test262.RegExpShield.Boundary.excluded_wrong_symbol
#print axioms JsProof.Test262.RegExpShield.Boundary.excluded_return_line
#print axioms JsProof.Test262.RegExpShield.Boundary.excluded_throw_line
#print axioms JsProof.Test262.RegExpShield.Boundary.excluded_postfix
#print axioms JsProof.Test262.RegExpShield.Boundary.excluded_space
#print axioms JsProof.Test262.RegExpShield.Boundary.excluded_limit
#print axioms JsProof.Test262.RegExpShield.Boundary.excluded_redeclare
#print axioms JsProof.Test262.RegExpShield.Boundary.excluded_global
#print axioms JsProof.Test262.RegExpShield.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpShield.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpShield.Boundary.excluded_empty
#print axioms JsProof.Test262.RegExpShield.Boundary.excluded_suffix
