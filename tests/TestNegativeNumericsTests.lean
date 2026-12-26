import TestNegativeNumerics
set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
namespace JsProof.Test262.Negative.Numerics
#print axioms JsProof.Test262.Negative.Numerics.check
#print axioms JsProof.Test262.Negative.Numerics.Scanned.covered
#print axioms JsProof.Test262.Negative.Numerics.digits_iff
#print axioms JsProof.Test262.Negative.Numerics.sound
#print axioms JsProof.Test262.Negative.Numerics.rejects_sound
#print axioms JsProof.Test262.Negative.Numerics.both
#print axioms JsProof.Test262.Negative.Numerics.rejects_both
#print axioms JsProof.Test262.Negative.Numerics.SyntaxError.excludes
example : check false "0;" = none := by rfl
example : check true "0;" = none := by rfl
example : check false "0n;" = none := by rfl
example : check true "0n;" = none := by rfl
example : check false "1_2_3;" = none := by rfl
example : check true "1_2_3;" = none := by rfl
example : check false "0xA_0_B;" = none := by rfl
example : check true "0xA_0_B;" = none := by rfl
example : check false "0o7_0_1n;" = none := by rfl
example : check true "0o7_0_1n;" = none := by rfl
example : check false "0B1_0n;" = none := by rfl
example : check true "0B1_0n;" = none := by rfl
example : check false ".0;" = none := by rfl
example : check true ".0;" = none := by rfl
example : check false "0.1;" = none := by rfl
example : check true "0.1;" = none := by rfl
example : check false "1.;" = none := by rfl
example : check true "1.;" = none := by rfl
example : check false "1.e3;" = none := by rfl
example : check true "1.e3;" = none := by rfl
example : check false ".1_2e3;" = none := by rfl
example : check true ".1_2e3;" = none := by rfl
example : check false "12e4;" = none := by rfl
example : check true "12e4;" = none := by rfl
example : check false "123_456.789;" = none := by rfl
example : check true "123_456.789;" = none := by rfl
example : check false "1e-2;" = none := by rfl
example : check true "1e-2;" = none := by rfl
example : check false "1e+2;" = none := by rfl
example : check true "1e+2;" = none := by rfl
example : check false "1n._;" = none := by rfl
example : check true "1n._;" = none := by rfl
example : check false "0x1.f;" = none := by rfl
example : check true "0x1.f;" = none := by rfl
example : check false "0b1._0;" = none := by rfl
example : check true "0b1._0;" = none := by rfl
example : check false "1.._1;" = none := by rfl
example : check true "1.._1;" = none := by rfl
example : check false "1e2._;" = none := by rfl
example : check true "1e2._;" = none := by rfl
example : check false "1 ._0;" = none := by rfl
example : check true "1 ._0;" = none := by rfl
example : check false "3 in [];" = none := by rfl
example : check true "3 in [];" = none := by rfl
example : check false "1.2.n;" = none := by rfl
example : check true "1.2.n;" = none := by rfl
example : check false "0xffn.e;" = none := by rfl
example : check true "0xffn.e;" = none := by rfl
example : check false "0n.e3;" = none := by rfl
example : check true "0n.e3;" = none := by rfl
example : check false "0xen;" = none := by rfl
example : check true "0xen;" = none := by rfl
example : check false "0xdead_beefn;" = none := by rfl
example : check true "0xdead_beefn;" = none := by rfl
example : check false "10n.toString();" = none := by rfl
example : check true "10n.toString();" = none := by rfl
example : check false "1/* comment */._;" = none := by rfl
example : check true "1/* comment */._;" = none := by rfl
example : check false "1 // 0x_\n;" = none := by rfl
example : check true "1 // 0x_\n;" = none := by rfl
example : check false "/* 0n_ */ 0;" = none := by rfl
example : check true "/* 0n_ */ 0;" = none := by rfl
example : check false "\"1__0\";" = none := by rfl
example : check true "\"1__0\";" = none := by rfl
example : check false "var y = 0o10;" = none := by rfl
example : check true "var y = 0o10;" = none := by rfl
example : check false "0x1; // 0o8" = none := by rfl
example : check true "0x1; // 0o8" = none := by rfl
example : check false "3/* gap */in [];" = none := by rfl
example : check true "3/* gap */in [];" = none := by rfl
example : check false "Number(0x11);" = none := by rfl
example : check true "Number(0x11);" = none := by rfl
example : check false "0b11n;" = none := by rfl
example : check true "0b11n;" = none := by rfl
example : check false "0o777n;" = none := by rfl
example : check true "0o777n;" = none := by rfl
example : check false "00;" = none := by rfl
example : SyntaxError true "00;" := rejects_sound (by rfl)
example : check false "08;" = none := by rfl
example : SyntaxError true "08;" := rejects_sound (by rfl)
example : check false "0007;" = none := by rfl
example : SyntaxError true "0007;" := rejects_sound (by rfl)
example : check false "var y = 010;" = none := by rfl
example : SyntaxError true "var y = 010;" := rejects_sound (by rfl)
example : check false "var a;\na = 0x1;\na = 01;" = none := by rfl
example : SyntaxError true "var a;\na = 0x1;\na = 01;" := rejects_sound (by rfl)
example : SyntaxError false "0b2n;" := rejects_sound (by rfl)
example : SyntaxError true "0b2n;" := rejects_sound (by rfl)
example : SyntaxError false "0xgn;" := rejects_sound (by rfl)
example : SyntaxError true "0xgn;" := rejects_sound (by rfl)
example : SyntaxError false "0X" := rejects_sound (by rfl)
example : SyntaxError true "0X" := rejects_sound (by rfl)
example : SyntaxError false "0o9n;" := rejects_sound (by rfl)
example : SyntaxError true "0o9n;" := rejects_sound (by rfl)
example : SyntaxError false "0b;" := rejects_sound (by rfl)
example : SyntaxError true "0b;" := rejects_sound (by rfl)
example : SyntaxError false "0b_1;" := rejects_sound (by rfl)
example : SyntaxError true "0b_1;" := rejects_sound (by rfl)
example : SyntaxError false "0b1__0;" := rejects_sound (by rfl)
example : SyntaxError true "0b1__0;" := rejects_sound (by rfl)
example : SyntaxError false "0B0_;" := rejects_sound (by rfl)
example : SyntaxError true "0B0_;" := rejects_sound (by rfl)
example : SyntaxError false "0x_1n;" := rejects_sound (by rfl)
example : SyntaxError true "0x_1n;" := rejects_sound (by rfl)
example : SyntaxError false "0X0__0;" := rejects_sound (by rfl)
example : SyntaxError true "0X0__0;" := rejects_sound (by rfl)
example : SyntaxError false "0O1__0n;" := rejects_sound (by rfl)
example : SyntaxError true "0O1__0n;" := rejects_sound (by rfl)
example : SyntaxError false "0o0_;" := rejects_sound (by rfl)
example : SyntaxError true "0o0_;" := rejects_sound (by rfl)
example : SyntaxError false "0_0;" := rejects_sound (by rfl)
example : SyntaxError true "0_0;" := rejects_sound (by rfl)
example : SyntaxError false "0_1n;" := rejects_sound (by rfl)
example : SyntaxError true "0_1n;" := rejects_sound (by rfl)
example : SyntaxError false "00_1;" := rejects_sound (by rfl)
example : SyntaxError true "00_1;" := rejects_sound (by rfl)
example : SyntaxError false "00n;" := rejects_sound (by rfl)
example : SyntaxError true "00n;" := rejects_sound (by rfl)
example : SyntaxError false "08n;" := rejects_sound (by rfl)
example : SyntaxError true "08n;" := rejects_sound (by rfl)
example : SyntaxError false "00o1;" := rejects_sound (by rfl)
example : SyntaxError true "00o1;" := rejects_sound (by rfl)
example : SyntaxError false "00b0;" := rejects_sound (by rfl)
example : SyntaxError true "00b0;" := rejects_sound (by rfl)
example : SyntaxError false "1__0;" := rejects_sound (by rfl)
example : SyntaxError true "1__0;" := rejects_sound (by rfl)
example : SyntaxError false "1_2_;" := rejects_sound (by rfl)
example : SyntaxError true "1_2_;" := rejects_sound (by rfl)
example : SyntaxError false "1_n;" := rejects_sound (by rfl)
example : SyntaxError true "1_n;" := rejects_sound (by rfl)
example : SyntaxError false "0e0n;" := rejects_sound (by rfl)
example : SyntaxError true "0e0n;" := rejects_sound (by rfl)
example : SyntaxError false "1e1n;" := rejects_sound (by rfl)
example : SyntaxError true "1e1n;" := rejects_sound (by rfl)
example : SyntaxError false "1.2n;" := rejects_sound (by rfl)
example : SyntaxError true "1.2n;" := rejects_sound (by rfl)
example : SyntaxError false ".0n;" := rejects_sound (by rfl)
example : SyntaxError true ".0n;" := rejects_sound (by rfl)
example : SyntaxError false "10._;" := rejects_sound (by rfl)
example : SyntaxError true "10._;" := rejects_sound (by rfl)
example : SyntaxError false ".0_e1;" := rejects_sound (by rfl)
example : SyntaxError true ".0_e1;" := rejects_sound (by rfl)
example : SyntaxError false "10.0_e1;" := rejects_sound (by rfl)
example : SyntaxError true "10.0_e1;" := rejects_sound (by rfl)
example : SyntaxError false "10._e1;" := rejects_sound (by rfl)
example : SyntaxError true "10._e1;" := rejects_sound (by rfl)
example : SyntaxError false "._;" := rejects_sound (by rfl)
example : SyntaxError true "._;" := rejects_sound (by rfl)
example : SyntaxError false "1\\u005F0n;" := rejects_sound (by rfl)
example : SyntaxError true "1\\u005F0n;" := rejects_sound (by rfl)
example : SyntaxError false "0\\u00620;" := rejects_sound (by rfl)
example : SyntaxError true "0\\u00620;" := rejects_sound (by rfl)
example : SyntaxError false "0\\u006f0;" := rejects_sound (by rfl)
example : SyntaxError true "0\\u006f0;" := rejects_sound (by rfl)
example : SyntaxError false "3in [];" := rejects_sound (by rfl)
example : SyntaxError true "3in [];" := rejects_sound (by rfl)
example : SyntaxError false "/* first */ 0xg; // trailing" := rejects_sound (by rfl)
example : SyntaxError true "/* first */ 0xg; // trailing" := rejects_sound (by rfl)
example : SyntaxError false "$DONOTEVALUATE();\nvar x = 00n;" := rejects_sound (by rfl)
example : SyntaxError true "$DONOTEVALUATE();\nvar x = 00n;" := rejects_sound (by rfl)
example : SyntaxError false "$DONOTEVALUATE();\n0o_1n;" := rejects_sound (by rfl)
example : SyntaxError true "$DONOTEVALUATE();\n0o_1n;" := rejects_sound (by rfl)
example : check false "1.0.0;" = none := by rfl
example : check false "1_ /* no */ 2;" = none := by rfl
example : check false "0x0.0;" = none := by rfl
example : check false "1e-" = none := by rfl
example : check false "1e+" = none := by rfl
example : check false "0x; /*" = none := by rfl
example : check false "1_0; trailing" = none := by rfl
example : check false "1_0; 1__2;" = none := by rfl
example : check false "1_.n;" = none := by rfl
example : check false "1_0 ;" = none := by rfl
example : check false "1n.0n;" = none := by rfl
example : check false "1.0\\u005F;" = none := by rfl
example : check false "0\\u{62}0;" = none := by rfl
example : check false "0b2n+2;" = none := by rfl
example : check false "0b /* gap */ 2;" = none := by rfl
example : check false "x + 0__1;" = none := by rfl
example : check false "3 in []" = none := by rfl
example : check false "3in;" = none := by rfl
example : ¬ SyntaxError false "07;" :=
  JsProof.Test262.Negative.Numerics.control (shape := .integer .decimal false ['0','7'])
    (by rfl) (.legacy rfl (digits_iff.mp (by rfl)) rfl)
example : ¬ SyntaxError true "0Xf_fn;" :=
  JsProof.Test262.Negative.Numerics.control (shape := .integer .hex true ['f','_','f'])
    (by rfl) (.based (by intro h; cases h) (digits_iff.mp (by rfl)))
#print axioms JsProof.Test262.Negative.Numerics.control
end JsProof.Test262.Negative.Numerics
