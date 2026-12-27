import TestNegativeLexical
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace JsProof.Test262.Negative.LexicalErrors
#print axioms JsProof.Test262.Negative.LexicalErrors.IdentifierCode.checked
#print axioms JsProof.Test262.Negative.LexicalErrors.neither_tilde
#print axioms JsProof.Test262.Negative.LexicalErrors.neither_mvs
#print axioms JsProof.Test262.Negative.LexicalErrors.initial_joiner
#print axioms JsProof.Test262.Negative.LexicalErrors.closed_iff
#print axioms JsProof.Test262.Negative.LexicalErrors.direct_mvs
#print axioms JsProof.Test262.Negative.LexicalErrors.direct_tilde
#print axioms JsProof.Test262.Negative.LexicalErrors.escaped_part
#print axioms JsProof.Test262.Negative.LexicalErrors.escaped_initial
#print axioms JsProof.Test262.Negative.LexicalErrors.Permitted.checked
#print axioms JsProof.Test262.Negative.LexicalErrors.Permitted.sloppy
#print axioms JsProof.Test262.Negative.LexicalErrors.check
#print axioms JsProof.Test262.Negative.LexicalErrors.explains
#print axioms JsProof.Test262.Negative.LexicalErrors.sound
#print axioms JsProof.Test262.Negative.LexicalErrors.rejects_sound
#print axioms JsProof.Test262.Negative.LexicalErrors.rejects_both
#print axioms JsProof.Test262.Negative.LexicalErrors.SyntaxError.excludes
example : check false "var \\u0078;" = none := by rfl
example : check true "var \\u0078;" = none := by rfl
example : check false "var\\u200C;" = none := by rfl
example : check true "var\\u200C;" = none := by rfl
example : check false "var\\u200D;" = none := by rfl
example : check true "var\\u200D;" = none := by rfl
example : check false "var x\\u200D;" = none := by rfl
example : check true "var x\\u200D;" = none := by rfl
example : check false "var a\\u{200c};" = none := by rfl
example : check true "var a\\u{200c};" = none := by rfl
example : check false "var a‍;" = none := by rfl
example : check true "var a‍;" = none := by rfl
example : check false "var a‌;" = none := by rfl
example : check true "var a‌;" = none := by rfl
example : check false "var x ;" = none := by rfl
example : check true "var x ;" = none := by rfl
example : check false "var\tfoo;" = none := by rfl
example : check true "var\tfoo;" = none := by rfl
example : check false "var foo;" = none := by rfl
example : check true "var foo;" = none := by rfl
example : check false "var foo=1;" = none := by rfl
example : check true "var foo=1;" = none := by rfl
example : check false "var \\u{0000000078};" = none := by rfl
example : check true "var \\u{0000000078};" = none := by rfl
example : check false "let x=2;" = none := by rfl
example : check true "let x=2;" = none := by rfl
example : check false "var \\u03B1;" = none := by rfl
example : check true "var \\u03B1;" = none := by rfl
example : check false "var q='';" = none := by rfl
example : check true "var q='';" = none := by rfl
example : check false "'a'\n'b';" = none := by rfl
example : check true "'a'\n'b';" = none := by rfl
example : check false "'a'/*\n*/'b';" = none := by rfl
example : check true "'a'/*\n*/'b';" = none := by rfl
example : check false "' ';" = none := by rfl
example : check true "' ';" = none := by rfl
example : check false "' ';" = none := by rfl
example : check true "' ';" = none := by rfl
example : check false "var q='\\\n';" = none := by rfl
example : check true "var q='\\\n';" = none := by rfl
example : check false "var t=';';" = none := by rfl
example : check true "var t=';';" = none := by rfl
example : check false "`one\ntwo`;" = none := by rfl
example : check true "`one\ntwo`;" = none := by rfl
example : check false "'lit'==1;" = none := by rfl
example : check true "'lit'==1;" = none := by rfl
example : check false "'x'===1;" = none := by rfl
example : check true "'x'===1;" = none := by rfl
example : check false "a in obj;" = none := by rfl
example : check true "a in obj;" = none := by rfl
example : check false "this instanceof Object;" = none := by rfl
example : check true "this instanceof Object;" = none := by rfl
example : check false "typeof x;" = none := by rfl
example : check true "typeof x;" = none := by rfl
example : check false "void x;" = none := by rfl
example : check true "void x;" = none := by rfl
example : check false "delete this.x;" = none := by rfl
example : check true "delete this.x;" = none := by rfl
example : check false "a\nb;" = none := by rfl
example : check true "a\nb;" = none := by rfl
example : check false "async function f() {}" = none := by rfl
example : check true "async function f() {}" = none := by rfl
example : check false "/*ok*/" = none := by rfl
example : check true "/*ok*/" = none := by rfl
example : check false "/**/" = none := by rfl
example : check true "/**/" = none := by rfl
example : check false "/* */x*/ok/;" = none := by rfl
example : check true "/* */x*/ok/;" = none := by rfl
example : check false "; \n -->" = none := by rfl
example : check true "; \n -->" = none := by rfl
example : check false ";/*\n*/-->" = none := by rfl
example : check true ";/*\n*/-->" = none := by rfl
example : check false "// comment\nx;" = none := by rfl
example : check true "// comment\nx;" = none := by rfl
example : check false "// comment x;" = none := by rfl
example : check true "// comment x;" = none := by rfl
example : check false "this\nvalue;" = none := by rfl
example : check true "this\nvalue;" = none := by rfl
example : check false "`${'\\07'}`;" = none := by rfl
example : SyntaxError true "`${'\\07'}`;" := rejects_sound (by rfl)
example : check false "`${\"\\30\"}`;" = none := by rfl
example : SyntaxError true "`${\"\\30\"}`;" := rejects_sound (by rfl)
example : SyntaxError false "var \\u200D;" := rejects_sound (by rfl)
example : SyntaxError true "var \\u200D;" := rejects_sound (by rfl)
example : SyntaxError false "var /**/\\u200C;" := rejects_sound (by rfl)
example : SyntaxError true "var /**/\\u200C;" := rejects_sound (by rfl)
example : SyntaxError false "var \\u2E2F;" := rejects_sound (by rfl)
example : SyntaxError true "var \\u2E2F;" := rejects_sound (by rfl)
example : SyntaxError false "var a\\u2E2f;" := rejects_sound (by rfl)
example : SyntaxError true "var a\\u2E2f;" := rejects_sound (by rfl)
example : SyntaxError false "var ⸯ;" := rejects_sound (by rfl)
example : SyntaxError true "var ⸯ;" := rejects_sound (by rfl)
example : SyntaxError false "var aⸯ;" := rejects_sound (by rfl)
example : SyntaxError true "var aⸯ;" := rejects_sound (by rfl)
example : SyntaxError false "var᠎foo;" := rejects_sound (by rfl)
example : SyntaxError true "var᠎foo;" := rejects_sound (by rfl)
example : SyntaxError false "var\\u000Ax;" := rejects_sound (by rfl)
example : SyntaxError true "var\\u000Ax;" := rejects_sound (by rfl)
example : SyntaxError false "var\\u000Dx;" := rejects_sound (by rfl)
example : SyntaxError true "var\\u000Dx;" := rejects_sound (by rfl)
example : SyntaxError false "var\\u0009x;" := rejects_sound (by rfl)
example : SyntaxError true "var\\u0009x;" := rejects_sound (by rfl)
example : SyntaxError false "var\\u000Bx;" := rejects_sound (by rfl)
example : SyntaxError true "var\\u000Bx;" := rejects_sound (by rfl)
example : SyntaxError false "var\\u000Cx;" := rejects_sound (by rfl)
example : SyntaxError true "var\\u000Cx;" := rejects_sound (by rfl)
example : SyntaxError false "var\\u0020x;" := rejects_sound (by rfl)
example : SyntaxError true "var\\u0020x;" := rejects_sound (by rfl)
example : SyntaxError false "var\\u00A0x;" := rejects_sound (by rfl)
example : SyntaxError true "var\\u00A0x;" := rejects_sound (by rfl)
example : SyntaxError false "var\\u2028x;" := rejects_sound (by rfl)
example : SyntaxError true "var\\u2028x;" := rejects_sound (by rfl)
example : SyntaxError false "var\\u2029x;" := rejects_sound (by rfl)
example : SyntaxError true "var\\u2029x;" := rejects_sound (by rfl)
example : SyntaxError false "var \\u{00_76}=1;" := rejects_sound (by rfl)
example : SyntaxError true "var \\u{00_76}=1;" := rejects_sound (by rfl)
example : SyntaxError false "\\u00281\\u0029;" := rejects_sound (by rfl)
example : SyntaxError true "\\u00281\\u0029;" := rejects_sound (by rfl)
example : SyntaxError false "x=1;this\\u002Ey;" := rejects_sound (by rfl)
example : SyntaxError true "x=1;this\\u002Ey;" := rejects_sound (by rfl)
example : SyntaxError false "1\\u002C2;" := rejects_sound (by rfl)
example : SyntaxError true "1\\u002C2;" := rejects_sound (by rfl)
example : SyntaxError false "\\u003B;" := rejects_sound (by rfl)
example : SyntaxError true "\\u003B;" := rejects_sound (by rfl)
example : SyntaxError false "var x=';\n" := rejects_sound (by rfl)
example : SyntaxError true "var x=';\n" := rejects_sound (by rfl)
example : SyntaxError false "var x=''';" := rejects_sound (by rfl)
example : SyntaxError true "var x=''';" := rejects_sound (by rfl)
example : SyntaxError false "var x='''';" := rejects_sound (by rfl)
example : SyntaxError true "var x='''';" := rejects_sound (by rfl)
example : SyntaxError false "var x=\";\n" := rejects_sound (by rfl)
example : SyntaxError true "var x=\";\n" := rejects_sound (by rfl)
example : SyntaxError false "var x=\"\"\";" := rejects_sound (by rfl)
example : SyntaxError true "var x=\"\"\";" := rejects_sound (by rfl)
example : SyntaxError false "var x=\"\"\"\";" := rejects_sound (by rfl)
example : SyntaxError true "var x=\"\"\"\";" := rejects_sound (by rfl)
example : SyntaxError false "var x='a' 'b';" := rejects_sound (by rfl)
example : SyntaxError true "var x='a' 'b';" := rejects_sound (by rfl)
example : SyntaxError false "'x'=1;" := rejects_sound (by rfl)
example : SyntaxError true "'x'=1;" := rejects_sound (by rfl)
example : SyntaxError false "\"\ny\";" := rejects_sound (by rfl)
example : SyntaxError true "\"\ny\";" := rejects_sound (by rfl)
example : SyntaxError false "'\rx';" := rejects_sound (by rfl)
example : SyntaxError true "'\rx';" := rejects_sound (by rfl)
example : SyntaxError false "/*/" := rejects_sound (by rfl)
example : SyntaxError true "/*/" := rejects_sound (by rfl)
example : SyntaxError false "/* unfinished" := rejects_sound (by rfl)
example : SyntaxError true "/* unfinished" := rejects_sound (by rfl)
example : SyntaxError false "/*x*/ =1; */" := rejects_sound (by rfl)
example : SyntaxError true "/*x*/ =1; */" := rejects_sound (by rfl)
example : SyntaxError false "x*/" := rejects_sound (by rfl)
example : SyntaxError true "x*/" := rejects_sound (by rfl)
example : SyntaxError false ";-->" := rejects_sound (by rfl)
example : SyntaxError true ";-->" := rejects_sound (by rfl)
example : SyntaxError false "function f(){#!\n}" := rejects_sound (by rfl)
example : SyntaxError true "function f(){#!\n}" := rejects_sound (by rfl)
example : SyntaxError false "{#!\n}" := rejects_sound (by rfl)
example : SyntaxError true "{#!\n}" := rejects_sound (by rfl)
example : SyntaxError false "// line\rthis word" := rejects_sound (by rfl)
example : SyntaxError true "// line\rthis word" := rejects_sound (by rfl)
example : SyntaxError false "//line\nleft right" := rejects_sound (by rfl)
example : SyntaxError true "//line\nleft right" := rejects_sound (by rfl)
example : SyntaxError false "// line ??? (invalid)" := rejects_sound (by rfl)
example : SyntaxError true "// line ??? (invalid)" := rejects_sound (by rfl)
example : SyntaxError false "// line ??? (invalid)" := rejects_sound (by rfl)
example : SyntaxError true "// line ??? (invalid)" := rejects_sound (by rfl)
example : SyntaxError false "/*\n*/ two words -->" := rejects_sound (by rfl)
example : SyntaxError true "/*\n*/ two words -->" := rejects_sound (by rfl)
example : check false "var \\u{zz};" = none := by rfl
example : check false "var αβ = 4;" = none := by rfl
example : check false "/*ok*/x*/[/]/;" = none := by rfl
example : check false "var q=\"abc" = none := by rfl
example : check false "s = `text`;" = none := by rfl
example : check false "'foo' + 'bar'" = none := by rfl
example : check false "!!false;" = none := by rfl
example : ¬ SyntaxError false "var\\u200D;" := by
  refine control (claim := .identifier .rest 0x200d) (by rfl) ?_
  apply Permitted.identifier
  constructor
  · intro h; exact False.elim ((by decide : ¬ (0x200d < 128)) h)
  · rfl
  · decide
  · decide
  · decide
  · decide
  · decide
example : ¬ SyntaxError false "x\nword" :=
  control (claim := .pair ⟨⟨"x", false⟩, ⟨"word", false⟩, true⟩)
    (by rfl) (.pair (fun _ => .inl rfl))
#print axioms JsProof.Test262.Negative.LexicalErrors.control
end JsProof.Test262.Negative.LexicalErrors
