import TestNegativeTargetsStrict
import TestNegativeStrict

set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace JsProof.Test262.Negative.Targets

-- Positive controls compiled independently as Scripts by synthetic.mjs.
example : check false "x = 1;" = none := by rfl
example : check true "x = 1;" = none := by rfl
example : check false "(x) = 1;" = none := by rfl
example : check true "(x) = 1;" = none := by rfl
example : check false "x.y <<= 1;" = none := by rfl
example : check true "x.y <<= 1;" = none := by rfl
example : check false "x.y ??= 1;" = none := by rfl
example : check true "x.y ??= 1;" = none := by rfl
example : check false "++x;" = none := by rfl
example : check true "++x;" = none := by rfl
example : check false "x++;" = none := by rfl
example : check true "x++;" = none := by rfl
example : check false "++x.y;" = none := by rfl
example : check true "++x.y;" = none := by rfl
example : check false "++x + y;" = none := by rfl
example : check true "++x + y;" = none := by rfl
example : check false "x + y++;" = none := by rfl
example : check true "x + y++;" = none := by rfl
example : check false "-x++;" = none := by rfl
example : check true "-x++;" = none := by rfl
example : check false "x+++y;" = none := by rfl
example : check true "x+++y;" = none := by rfl
example : check false "x-->y;" = none := by rfl
example : check true "x-->y;" = none := by rfl
example : check false "++x + y++;" = none := by rfl
example : check true "++x + y++;" = none := by rfl
example : check false "x => y = 1;" = none := by rfl
example : check true "x => y = 1;" = none := by rfl
example : check false "(x) => y = 1;" = none := by rfl
example : check true "(x) => y = 1;" = none := by rfl
example : check false "async x => y = 1;" = none := by rfl
example : check true "async x => y = 1;" = none := by rfl
example : check false "() => x = 1;" = none := by rfl
example : check true "() => x = 1;" = none := by rfl
example : check false "x ? y : z = 1;" = none := by rfl
example : check true "x ? y : z = 1;" = none := by rfl
example : check false "x, y = 1;" = none := by rfl
example : check true "x, y = 1;" = none := by rfl
example : check false "x = y = 1;" = none := by rfl
example : check true "x = y = 1;" = none := by rfl
example : check false "x ??= y = 1;" = none := by rfl
example : check true "x ??= y = 1;" = none := by rfl
example : check false "x = y += 1;" = none := by rfl
example : check true "x = y += 1;" = none := by rfl
example : check false "x ? 1 : (y = 2);" = none := by rfl
example : check true "x ? 1 : (y = 2);" = none := by rfl
example : check false "x == 1;" = none := by rfl
example : check true "x == 1;" = none := by rfl
example : check false "x === 1;" = none := by rfl
example : check true "x === 1;" = none := by rfl
example : check false "x >= 1;" = none := by rfl
example : check true "x >= 1;" = none := by rfl
example : check false "x !== 1;" = none := by rfl
example : check true "x !== 1;" = none := by rfl
example : check false "x <= 1;" = none := by rfl
example : check true "x <= 1;" = none := by rfl
example : check false "({x} = obj);" = none := by rfl
example : check true "({x} = obj);" = none := by rfl
example : check false "[x] = arr;" = none := by rfl
example : check true "[x] = arr;" = none := by rfl
example : check false "(x?.y).z = 1;" = none := by rfl
example : check true "(x?.y).z = 1;" = none := by rfl
example : check false "new F().x = 1;" = none := by rfl
example : check true "new F().x = 1;" = none := by rfl
example : check false "f().x = 1;" = none := by rfl
example : check true "f().x = 1;" = none := by rfl
example : check false "/* 1 = 2; */ x = 1;" = none := by rfl
example : check true "/* 1 = 2; */ x = 1;" = none := by rfl
example : check false "'1 = 2;';" = none := by rfl
example : check true "'1 = 2;';" = none := by rfl
example : check false "/1 = 2/;" = none := by rfl
example : check true "/1 = 2/;" = none := by rfl
example : check false "x = 1; // y + x = 1;" = none := by rfl
example : check true "x = 1; // y + x = 1;" = none := by rfl
example : check false "--> 1 = 1;" = none := by rfl
example : check true "--> 1 = 1;" = none := by rfl
example : check false "<!-- 1 = 1;" = none := by rfl
example : check true "<!-- 1 = 1;" = none := by rfl
example : check false "1 / 2;" = none := by rfl
example : check true "1 / 2;" = none := by rfl
example : check false "x /= 2;" = none := by rfl
example : check true "x /= 2;" = none := by rfl
example : check false "let y = x + 1;" = none := by rfl
example : check true "let y = x + 1;" = none := by rfl

-- The exact same bytes with and without the synthetic directive.
example : check false "eval = 1;" = none := by rfl
example : SyntaxError true "eval = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : check false "(arguments) = 1;" = none := by rfl
example : SyntaxError true "(arguments) = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : check false "eval >>= 1;" = none := by rfl
example : SyntaxError true "eval >>= 1;" := sound (reason := .invalidAssignment) (by rfl)
example : check false "++arguments;" = none := by rfl
example : SyntaxError true "++arguments;" := sound (reason := .invalidAssignment) (by rfl)
example : check false "eval--;" = none := by rfl
example : SyntaxError true "eval--;" := sound (reason := .invalidAssignment) (by rfl)

-- Explicit violations.
example : SyntaxError false "0 -= 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "0 -= 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "42 **= 2;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "42 **= 2;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "(1 << 2) = 3;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "(1 << 2) = 3;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "x / y = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "x / y = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "x !== y = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "x !== y = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "true + false = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "true + false = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "(x, y = 1) = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "(x, y = 1) = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "((x = 1)) = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "((x = 1)) = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "(x ? y : z) = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "(x ? y : z) = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "(x => x) = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "(x => x) = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "(async () => 1) = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "(async () => 1) = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "(function(){}) = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "(function(){}) = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "(class {}) = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "(class {}) = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "this++;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "this++;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "--this;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "--this;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "++(x + y);" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "++(x + y);" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "(x + y)++;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "(x + y)++;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "x++ = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "x++ = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "++x = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "++x = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "x?.y = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "x?.y = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "const obj = {}; obj?.y++;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "const obj = {}; obj?.y++;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "new F() = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "new F() = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "f() &&= 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "f() &&= 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "((f())) ??= 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "((f())) ??= 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError false "delete x.y = 1;" := sound (reason := .invalidAssignment) (by rfl)
example : SyntaxError true "delete x.y = 1;" := sound (reason := .invalidAssignment) (by rfl)

-- Unsupported, malformed and ambiguous inputs must not manufacture a proof.
example : check false "\"use strict\";\n1 = 1;" = none := by rfl
example : check false "x\n++;" = none := by rfl
example : check false "x/*a*/++;" = none := by rfl
example : check false "++\nthis;" = none := by rfl
example : check false "x.y.z = 1;" = none := by rfl
example : check false "0 += 1; /*" = none := by rfl
example : check false "1 = 1; trailing" = none := by rfl
example : check false "1 = 1" = none := by rfl
example : check false "x ?. 3 : 2;" = none := by rfl
example : check false "1 = 1; " = none := by rfl
example : check false "f() = 1;" = none := by rfl
example : check false "f() += 1;" = none := by rfl
example : check false "(f())++;" = none := by rfl
example : check false "++f();" = none := by rfl
example : check false "false===true;" = none := by rfl
example : check false "x = 1; /* 2 = 1;" = none := by rfl

end JsProof.Test262.Negative.Targets

#print axioms JsProof.Test262.Negative.SyntaxError.strict
#print axioms JsProof.Test262.Negative.both
#print axioms JsProof.Test262.Negative.Targets.check
#print axioms JsProof.Test262.Negative.Targets.Scanned.covered
#print axioms JsProof.Test262.Negative.Targets.inspect_sound
#print axioms JsProof.Test262.Negative.Targets.invalid_sound
#print axioms JsProof.Test262.Negative.Targets.invalid_complete
#print axioms JsProof.Test262.Negative.Targets.sound
#print axioms JsProof.Test262.Negative.Targets.rejects_sound
#print axioms JsProof.Test262.Negative.Targets.SyntaxError.excludes
#print axioms JsProof.Test262.Negative.Targets.SyntaxError.strict
#print axioms JsProof.Test262.Negative.Targets.both
