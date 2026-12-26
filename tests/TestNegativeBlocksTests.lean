import TestNegativeBlocks
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace JsProof.Test262.Negative.BlockErrors
#print axioms JsProof.Test262.Negative.BlockErrors.compatible_iff
#print axioms JsProof.Test262.Negative.BlockErrors.exposed_iff
#print axioms JsProof.Test262.Negative.BlockErrors.scope_iff
#print axioms JsProof.Test262.Negative.BlockErrors.WellScoped.pair
#print axioms JsProof.Test262.Negative.BlockErrors.strict_unique
#print axioms JsProof.Test262.Negative.BlockErrors.disjoint
#print axioms JsProof.Test262.Negative.BlockErrors.admitted_iff
#print axioms JsProof.Test262.Negative.BlockErrors.permitted_iff
#print axioms JsProof.Test262.Negative.BlockErrors.tokens_sound
#print axioms JsProof.Test262.Negative.BlockErrors.recognize_sound
#print axioms JsProof.Test262.Negative.BlockErrors.Isolated.scanned
#print axioms JsProof.Test262.Negative.BlockErrors.check
#print axioms JsProof.Test262.Negative.BlockErrors.explains
#print axioms JsProof.Test262.Negative.BlockErrors.sound
#print axioms JsProof.Test262.Negative.BlockErrors.rejects_sound
#print axioms JsProof.Test262.Negative.BlockErrors.rejects_both
#print axioms JsProof.Test262.Negative.BlockErrors.SyntaxError.excludes
example : check false "{let a;let b;}" = none := by rfl
example : check true "{let a;let b;}" = none := by rfl
example : check false "{ var x; var x; }" = none := by rfl
example : check true "{ var x; var x; }" = none := by rfl
example : check false "{ let x; {let x;} }" = none := by rfl
example : check true "{ let x; {let x;} }" = none := by rfl
example : check false "{ var x; {let x;} }" = none := by rfl
example : check true "{ var x; {let x;} }" = none := by rfl
example : check false "{ {let x;} var x; }" = none := by rfl
example : check true "{ {let x;} var x; }" = none := by rfl
example : check false "{ class C{} {class C{}} }" = none := by rfl
example : check true "{ class C{} {class C{}} }" = none := by rfl
example : check false "{ function f(){} { function f(){} } }" = none := by rfl
example : check true "{ function f(){} { function f(){} } }" = none := by rfl
example : check false "{ let f; {function f(){}} }" = none := by rfl
example : check true "{ let f; {function f(){}} }" = none := by rfl
example : check false "{ var f; {function f(){}} }" = none := by rfl
example : check true "{ var f; {function f(){}} }" = none := by rfl
example : check false "{ const x = 0; { const x = 1; } }" = none := by rfl
example : check true "{ const x = 0; { const x = 1; } }" = none := by rfl
example : check false "{ let value; { var Value; } }" = none := by rfl
example : check true "{ let value; { var Value; } }" = none := by rfl
example : check false "{ let x; function f(){var x;} }" = none := by rfl
example : check true "{ let x; function f(){var x;} }" = none := by rfl
example : check false "{ let x; /*var x;*/ }" = none := by rfl
example : check true "{ let x; /*var x;*/ }" = none := by rfl
example : check false "{ let x; // var x;\n }" = none := by rfl
example : check true "{ let x; // var x;\n }" = none := by rfl
example : check false "{ let x; /*var x;*/ let y; }" = none := by rfl
example : check true "{ let x; /*var x;*/ let y; }" = none := by rfl
example : check false "{ let x; var \\u0079; }" = none := by rfl
example : check true "{ let x; var \\u0079; }" = none := by rfl
example : check false "switch(x){case 1:{let f;}default:let f;}" = none := by rfl
example : check true "switch(x){case 1:{let f;}default:let f;}" = none := by rfl
example : check false "switch(x){case 1:var f;default:var f;}" = none := by rfl
example : check true "switch(x){case 1:var f;default:var f;}" = none := by rfl
example : check false "switch(x){case 1:class A{}default:class B{}}" = none := by rfl
example : check true "switch(x){case 1:class A{}default:class B{}}" = none := by rfl
example : check false "switch(x){case 1:let x;case 2:let y;default:const z=1;}" = none := by rfl
example : check true "switch(x){case 1:let x;case 2:let y;default:const z=1;}" = none := by rfl
example : check false "if(true){function f(){}}" = none := by rfl
example : check true "if(true){function f(){}}" = none := by rfl
example : check false "if(false) ; else {let x;}" = none := by rfl
example : check true "if(false) ; else {let x;}" = none := by rfl
example : check false "if(true) var x;" = none := by rfl
example : check true "if(true) var x;" = none := by rfl
example : check false "if(true) async\nfunction f(){}" = none := by rfl
example : check true "if(true) async\nfunction f(){}" = none := by rfl
example : check false "label: async/**/\nfunction f(){}" = none := by rfl
example : check true "label: async/**/\nfunction f(){}" = none := by rfl
example : check false "if(true) using\nx = 0;" = none := by rfl
example : check true "if(true) using\nx = 0;" = none := by rfl
example : check false "if(true) using /*\n*/x = 0;" = none := by rfl
example : check true "if(true) using /*\n*/x = 0;" = none := by rfl
example : check false "if(true) using in x;" = none := by rfl
example : check true "if(true) using in x;" = none := by rfl
example : check false "for(;;){const x=0;}" = none := by rfl
example : check true "for(;;){const x=0;}" = none := by rfl
example : check false "while (false) { function f(){} }" = none := by rfl
example : check true "while (false) { function f(){} }" = none := by rfl
example : check false "while(true) a: b: var x;" = none := by rfl
example : check true "while(true) a: b: var x;" = none := by rfl
example : check false "label: { let x; }" = none := by rfl
example : check true "label: { let x; }" = none := by rfl
example : check false "(function(){ \"use strict\"; { let x; let y; } })" = none := by rfl
example : check true "(function(){ \"use strict\"; { let x; let y; } })" = none := by rfl
example : check false "(function(){ \"use\\x20strict\"; { var x; var x; } })" = none := by rfl
example : check true "(function(){ \"use\\x20strict\"; { var x; var x; } })" = none := by rfl
example : check false "function f(){var x; var x;}" = none := by rfl
example : check true "function f(){var x; var x;}" = none := by rfl
example : check false "function f(){ {let x;} var x; }" = none := by rfl
example : check true "function f(){ {let x;} var x; }" = none := by rfl
example : check false "if (true) <!-- while (true) function z(){}\n 1;" = none := by rfl
example : check true "if (true) <!-- while (true) function z(){}\n 1;" = none := by rfl
example : check false "{ let x; <!-- var x;\n }" = none := by rfl
example : check true "{ let x; <!-- var x;\n }" = none := by rfl
example : check false "if(true) async/* */function f(){}" = none := by rfl
example : check true "if(true) async/* */function f(){}" = none := by rfl
example : check false "if (true) function f(){}" = none := by rfl
example : SyntaxError true "if (true) function f(){}" := rejects_sound (by rfl)
example : check false "if(false) ; else function f(){}" = none := by rfl
example : SyntaxError true "if(false) ; else function f(){}" := rejects_sound (by rfl)
example : check false "if(true) {} else function f(){}" = none := by rfl
example : SyntaxError true "if(true) {} else function f(){}" := rejects_sound (by rfl)
example : check false "label: function f(){}" = none := by rfl
example : SyntaxError true "label: function f(){}" := rejects_sound (by rfl)
example : check false "a: b: function f(){}" = none := by rfl
example : SyntaxError true "a: b: function f(){}" := rejects_sound (by rfl)
example : check false "{function f(){} function f(){}}" = none := by rfl
example : SyntaxError true "{function f(){} function f(){}}" := rejects_sound (by rfl)
example : check false "{function f(){} function \\u0066(){}}" = none := by rfl
example : SyntaxError true "{function f(){} function \\u0066(){}}" := rejects_sound (by rfl)
example : check false "switch(x){case 1:function f(){} default:function f(){}}" = none := by rfl
example : SyntaxError true "switch(x){case 1:function f(){} default:function f(){}}" := rejects_sound (by rfl)
example : SyntaxError false "{let f; var f;}" := rejects_sound (by rfl)
example : SyntaxError true "{let f; var f;}" := rejects_sound (by rfl)
example : SyntaxError false "{var f; let f;}" := rejects_sound (by rfl)
example : SyntaxError true "{var f; let f;}" := rejects_sound (by rfl)
example : SyntaxError false "{let f; let f;}" := rejects_sound (by rfl)
example : SyntaxError true "{let f; let f;}" := rejects_sound (by rfl)
example : SyntaxError false "{const f=0; class f{}}" := rejects_sound (by rfl)
example : SyntaxError true "{const f=0; class f{}}" := rejects_sound (by rfl)
example : SyntaxError false "{ let f; {var f;} }" := rejects_sound (by rfl)
example : SyntaxError true "{ let f; {var f;} }" := rejects_sound (by rfl)
example : SyntaxError false "{ {var f;} let f; }" := rejects_sound (by rfl)
example : SyntaxError true "{ {var f;} let f; }" := rejects_sound (by rfl)
example : SyntaxError false "{ var x; { let y; { var x; } } let x; }" := rejects_sound (by rfl)
example : SyntaxError true "{ var x; { let y; { var x; } } let x; }" := rejects_sound (by rfl)
example : SyntaxError false "{ let x; { { { var x; } } } }" := rejects_sound (by rfl)
example : SyntaxError true "{ let x; { { { var x; } } } }" := rejects_sound (by rfl)
example : SyntaxError false "{ function f(){} { var f; } }" := rejects_sound (by rfl)
example : SyntaxError true "{ function f(){} { var f; } }" := rejects_sound (by rfl)
example : SyntaxError false "{ function \\u0066(){} var f; }" := rejects_sound (by rfl)
example : SyntaxError true "{ function \\u0066(){} var f; }" := rejects_sound (by rfl)
example : SyntaxError false "{ function \\u{66}(){} class f{} }" := rejects_sound (by rfl)
example : SyntaxError true "{ function \\u{66}(){} class f{} }" := rejects_sound (by rfl)
example : SyntaxError false "{ function* f(){} function f(){} }" := rejects_sound (by rfl)
example : SyntaxError true "{ function* f(){} function f(){} }" := rejects_sound (by rfl)
example : SyntaxError false "{ async function f(){} function f(){} }" := rejects_sound (by rfl)
example : SyntaxError true "{ async function f(){} function f(){} }" := rejects_sound (by rfl)
example : SyntaxError false "{ async function* f(){} async function* f(){} }" := rejects_sound (by rfl)
example : SyntaxError true "{ async function* f(){} async function* f(){} }" := rejects_sound (by rfl)
example : SyntaxError false "{ using f = null; var f; }" := rejects_sound (by rfl)
example : SyntaxError true "{ using f = null; var f; }" := rejects_sound (by rfl)
example : SyntaxError false "(async function(){ \"use strict\"; { await using x=null; var x;} })" := rejects_sound (by rfl)
example : SyntaxError true "(async function(){ \"use strict\"; { await using x=null; var x;} })" := rejects_sound (by rfl)
example : SyntaxError false "function body(){ { let x; var x; } }" := rejects_sound (by rfl)
example : SyntaxError true "function body(){ { let x; var x; } }" := rejects_sound (by rfl)
example : SyntaxError false "switch(x){case 1:let f;default:let f;}" := rejects_sound (by rfl)
example : SyntaxError true "switch(x){case 1:let f;default:let f;}" := rejects_sound (by rfl)
example : SyntaxError false "switch(x){case 1:var f;case 2:class f{}default:;}" := rejects_sound (by rfl)
example : SyntaxError true "switch(x){case 1:var f;case 2:class f{}default:;}" := rejects_sound (by rfl)
example : SyntaxError false "switch (x){case y:let z;case 1:;case 2:;default:{var z;}}" := rejects_sound (by rfl)
example : SyntaxError true "switch (x){case y:let z;case 1:;case 2:;default:{var z;}}" := rejects_sound (by rfl)
example : SyntaxError false "switch(x){case 1:let x;default:var \\u0078;}" := rejects_sound (by rfl)
example : SyntaxError true "switch(x){case 1:let x;default:var \\u0078;}" := rejects_sound (by rfl)
example : SyntaxError false "if(true) let x;" := rejects_sound (by rfl)
example : SyntaxError true "if(true) let x;" := rejects_sound (by rfl)
example : SyntaxError false "if(true) class X{}" := rejects_sound (by rfl)
example : SyntaxError true "if(true) class X{}" := rejects_sound (by rfl)
example : SyntaxError false "if(true) const x=0;" := rejects_sound (by rfl)
example : SyntaxError true "if(true) const x=0;" := rejects_sound (by rfl)
example : SyntaxError false "if(false); else let x;" := rejects_sound (by rfl)
example : SyntaxError true "if(false); else let x;" := rejects_sound (by rfl)
example : SyntaxError false "if(true){} else const x=1;" := rejects_sound (by rfl)
example : SyntaxError true "if(true){} else const x=1;" := rejects_sound (by rfl)
example : SyntaxError false "if(true) function* f(){}" := rejects_sound (by rfl)
example : SyntaxError true "if(true) function* f(){}" := rejects_sound (by rfl)
example : SyntaxError false "if(false) async function f(){}" := rejects_sound (by rfl)
example : SyntaxError true "if(false) async function f(){}" := rejects_sound (by rfl)
example : SyntaxError false "if(true) async function* f(){}" := rejects_sound (by rfl)
example : SyntaxError true "if(true) async function* f(){}" := rejects_sound (by rfl)
example : SyntaxError false "if(true) a: b: function f(){}" := rejects_sound (by rfl)
example : SyntaxError true "if(true) a: b: function f(){}" := rejects_sound (by rfl)
example : SyntaxError false "while(false) function f(){}" := rejects_sound (by rfl)
example : SyntaxError true "while(false) function f(){}" := rejects_sound (by rfl)
example : SyntaxError false "while(false) a: function f(){}" := rejects_sound (by rfl)
example : SyntaxError true "while(false) a: function f(){}" := rejects_sound (by rfl)
example : SyntaxError false "do function f(){} while(false);" := rejects_sound (by rfl)
example : SyntaxError true "do function f(){} while(false);" := rejects_sound (by rfl)
example : SyntaxError false "for(let x of []) function f(){}" := rejects_sound (by rfl)
example : SyntaxError true "for(let x of []) function f(){}" := rejects_sound (by rfl)
example : SyntaxError false "for (var i in {}) a: b: function f(){}" := rejects_sound (by rfl)
example : SyntaxError true "for (var i in {}) a: b: function f(){}" := rejects_sound (by rfl)
example : SyntaxError false "for(;;) class C{}" := rejects_sound (by rfl)
example : SyntaxError true "for(;;) class C{}" := rejects_sound (by rfl)
example : SyntaxError false "for(;;) const x=0;" := rejects_sound (by rfl)
example : SyntaxError true "for(;;) const x=0;" := rejects_sound (by rfl)
example : SyntaxError false "for(;;) let x;" := rejects_sound (by rfl)
example : SyntaxError true "for(;;) let x;" := rejects_sound (by rfl)
example : SyntaxError false "with(obj) function f(){}" := rejects_sound (by rfl)
example : SyntaxError true "with(obj) function f(){}" := rejects_sound (by rfl)
example : SyntaxError false "with(obj) a: function f(){}" := rejects_sound (by rfl)
example : SyntaxError true "with(obj) a: function f(){}" := rejects_sound (by rfl)
example : SyntaxError false "label: let x;" := rejects_sound (by rfl)
example : SyntaxError true "label: let x;" := rejects_sound (by rfl)
example : SyntaxError false "label: using x=null;" := rejects_sound (by rfl)
example : SyntaxError true "label: using x=null;" := rejects_sound (by rfl)
example : SyntaxError false "async function f(){ label: await using x=null; }" := rejects_sound (by rfl)
example : SyntaxError true "async function f(){ label: await using x=null; }" := rejects_sound (by rfl)
example : SyntaxError false "label: function* f(){}" := rejects_sound (by rfl)
example : SyntaxError true "label: function* f(){}" := rejects_sound (by rfl)
example : SyntaxError false "label: async function f(){}" := rejects_sound (by rfl)
example : SyntaxError true "label: async function f(){}" := rejects_sound (by rfl)
example : SyntaxError false "label: class C{}" := rejects_sound (by rfl)
example : SyntaxError true "label: class C{}" := rejects_sound (by rfl)
example : SyntaxError false "if (true) let /* no newline */ x;" := rejects_sound (by rfl)
example : SyntaxError true "if (true) let /* no newline */ x;" := rejects_sound (by rfl)
example : SyntaxError false "if (true) async/**/function f(){}" := rejects_sound (by rfl)
example : SyntaxError true "if (true) async/**/function f(){}" := rejects_sound (by rfl)
example : SyntaxError false "$DONOTEVALUATE(); /* header */ {let item;var item;}" := rejects_sound (by rfl)
example : SyntaxError true "$DONOTEVALUATE(); /* header */ {let item;var item;}" := rejects_sound (by rfl)
example : check false "{let x; let x;" = none := by rfl
example : check false "function f(){ let x; var x; }" = none := by rfl
example : check false "({let:1,let:2})" = none := by rfl
example : check false "let x;var x;" = none := by rfl
example : check false "switch(x){case 1:let x; case 2: var x;" = none := by rfl
example : check false "if(x) const {x}=o;" = none := by rfl
example : check false "if(x) let\nx;" = none := by rfl
example : check false "if(x) let/*\n*/x;" = none := by rfl
example : check false "{ let\nx; var x; }" = none := by rfl
example : check false "{let x; /x/.test(\"hello\"); var x;}" = none := by rfl
example : check false "{let x; -->\nvar x;}" = none := by rfl
example : check false "if(x) let\nx;" = none := by rfl
example : check false "if(x) let/*\n*/x;" = none := by rfl
example : check false "if(x) let/* */x;" = none := by rfl
example : check false "if(x) let \r\nx=0;" = none := by rfl
example : check false "if(x) let in obj;" = none := by rfl
example : check false "if(x) let instanceof obj;" = none := by rfl
example : check false "with(obj) var x;" = none := by rfl
example : ¬ SyntaxError false "if(true) function f(){}" :=
  control (claim := .placed .conditional .ordinary) (by rfl) (.placed .branch)
example : ¬ SyntaxError true "{let f;{let f;}}" :=
  control (claim := .names .block [⟨.lexical, "f"⟩]) (by rfl)
    (permitted_iff.mp (by rfl))
#print axioms JsProof.Test262.Negative.BlockErrors.control
end JsProof.Test262.Negative.BlockErrors
