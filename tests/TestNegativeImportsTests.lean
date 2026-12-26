import TestNegativeImports

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Imports

-- Parsed legal controls must actually reach the grammar, including
-- trailing commas, both optional phases and assignable member targets.
private def passes (strict : Bool) (text : String) : Bool :=
  (inspect strict text).isSome && !(rejects strict text)

theorem legal : ([
    "import('p')", "import.source('p')", "import.defer('p')", "import('p',)",
    "import('p', {})", "import('p', {},)", "typeof import('p')",
    "import('p').x = 1", "++import('p').x", "import('p').x.y++",
    "async function f() { return await import('x'); }",
    "function* f() { import('x',yield); }",
    "if (ok) { import('p'); }", "if (flag) {} else import('p');",
    "label: { import('p') }", "let get = () => import('p');",
    "let value = 0; while (!value) { value++; import('p'); }",
    "let get = () => { import('p'); };",
    "/* import() */ import('import()');"
  ].all (passes true)) = true := by rfl

-- A different syntax class, a broken surrounding statement or an
-- unparsed suffix must not create a violation.
theorem unsupported : ([
    "new (import('p'))", "obj.import()", "x.import.source()", "({ import() {} });",
    "class C { import() {} }", "'new import()'", "// import()\nlet a = 42;",
    "import('p')\n++k", "import('p') = ", "import('unterminated);", "import() trailing",
    "import() /* open", "import() ; import('p');", "import(..)", "import(/*"
  ].all fun s => !(rejects false s)) = true := by rfl

example : check false "import()" = some .arity := by rfl
example : check false "import('x', {}, 'z')" = some .arity := by rfl
example : check false "import(...['x'])" = some .spread := by rfl
example : check false "import.source(...xs)" = some .spread := by rfl
example : check false "import.defer()" = some .arity := by rfl
example : check false "import.other('p')" = some .phase := by rfl
example : check false "typeof import.source.missing" = some .phase := by rfl
example : check false "typeof import.source" = some .missingArguments := by rfl
example : check false "typeof import" = some .missingArguments := by rfl
example : check false "im\\u0070ort('p');" = some .escapedKeyword := by rfl
example : check false "import('x',yield)" = none := by rfl
example : check true "import('x',yield)" = some .restrictedIdentifier := by rfl
example : check false "++import('p')" = some .assignmentTarget := by rfl
example : check false "import('p')--" = some .assignmentTarget := by rfl
example : check false "import('p') = 1;" = some .assignmentTarget := by rfl
example : check false "import('p') >>>= 1;" = some .assignmentTarget := by rfl
example : check false "import('p') **= 1;" = some .assignmentTarget := by rfl
example : check false "with (new import('p')) {}" = some .newExpression := by rfl
example : check false "new import.source('p').field" = some .newExpression := by rfl
example : check false "new import.defer('p').field" = some .newExpression := by rfl
example : check false "new import('p').field" = some .newExpression := by rfl

theorem inside_arrow :
    SyntaxError false "let f = () => { new import('p').v; };" ∧
    SyntaxError true "let f = () => { new import('p').v; };" :=
  rejects_both (by rfl)

end JsProof.Test262.Negative.Imports
#print axioms JsProof.Test262.Negative.Imports.scan_sound
#print axioms JsProof.Test262.Negative.Imports.Scanned.covered
#print axioms JsProof.Test262.Negative.Imports.recognize_scanned
#print axioms JsProof.Test262.Negative.Imports.selected_iff
#print axioms JsProof.Test262.Negative.Imports.argument_iff
#print axioms JsProof.Test262.Negative.Imports.arguments_iff
#print axioms JsProof.Test262.Negative.Imports.position_iff
#print axioms JsProof.Test262.Negative.Imports.violation_iff
#print axioms JsProof.Test262.Negative.Imports.Permitted.sloppy
#print axioms JsProof.Test262.Negative.Imports.explains
#print axioms JsProof.Test262.Negative.Imports.diagnosis
#print axioms JsProof.Test262.Negative.Imports.sound
#print axioms JsProof.Test262.Negative.Imports.rejects_sound
#print axioms JsProof.Test262.Negative.Imports.rejects_iff
#print axioms JsProof.Test262.Negative.Imports.control
#print axioms JsProof.Test262.Negative.Imports.SyntaxError.excludes
#print axioms JsProof.Test262.Negative.Imports.SyntaxError.strict
#print axioms JsProof.Test262.Negative.Imports.rejects_both
#print axioms JsProof.Test262.Negative.Imports.legal
#print axioms JsProof.Test262.Negative.Imports.unsupported
#print axioms JsProof.Test262.Negative.Imports.inside_arrow
