import Test262Reflexivity
import Test262Unicode

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.Unicode.Controls

def literal : Proposal := ⟨⟨false,false,false⟩,[(0x391,1),(0x10400,0)]⟩
def escaped : Proposal := ⟨⟨true,false,true⟩,literal.runs⟩
def joined : Proposal := ⟨⟨false,true,true⟩,[(0x0300,1),(0x200c,1)]⟩

theorem mixed : ∀ strict, Pass strict (script strict "// ok\n\n\nvar Α;\nvar Β;\nvar 𐐀;\n") :=
  pass (p := literal) (header := "// ok\n") (body := "\n\nvar Α;\nvar Β;\nvar 𐐀;\n")
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem suffix : joined.text = "\n\nvar _\\u0300\\u0301\\u200C\\u200D;\n" := by kernel_rfl

theorem fieldsExample : ∀ strict, Pass strict (script strict
    "\n\nclass _ {\n  #\\u0391;\n  #\\u0392;\n  #\\u{10400};\n};\n") :=
  pass (p := escaped) (header := "") (body :=
    "\n\nclass _ {\n  #\\u0391;\n  #\\u0392;\n  #\\u{10400};\n};\n")
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem repeated : checkRuns idStart 128 [(0x391,0),(0x391,0)] = false := by kernel_rfl
theorem overlaps : checkRuns idStart 128 [(0x391,2),(0x393,1)] = false := by kernel_rfl
theorem decreasing : checkRuns idStart 128 [(0x393,0),(0x391,0)] = false := by kernel_rfl
-- A range cannot jump across U+037E even with valid endpoints.
theorem punct : checkRuns idStart 128 [(0x037d,2)] = false := by kernel_rfl
theorem surrogate : checkRuns (.node 0 0x10ffff .empty .empty) 128 [(0xd7ff,0x801)] = false :=
  by kernel_rfl
theorem beyond : checkRuns (.node 0 0x110000 .empty .empty) 128 [(0x110000,0)] = false :=
  by kernel_rfl
theorem empty : (Proposal.mk escaped.form []).ok = false := by kernel_rfl
theorem asciiDigit : (start 48,follow 48) = (false,true) := by kernel_rfl
theorem invalidStart : checkRuns idStart 128 joined.runs = false := by kernel_rfl
theorem continued : joined.ok = true := by kernel_rfl
theorem noExtraStatement : (literal.text == "\n\nvar Α;\nvar Β;\nvar 𐐀;\nthrow 1;\n") = false :=
  by kernel_rfl
theorem privatePrefix : (escaped.text == "\n\nclass _ {\n  Α;\n  Β;\n  𐐀;\n};\n") = false :=
  by kernel_rfl

theorem twoSlices :
    "var Α;\n" ++ "var Β;\nvar 𐐀;\n" =
      middle literal.form (expand ([(0x391,0)] ++ [(0x392,0),(0x10400,0)])) :=
  Unicode.join (left := [(0x391,0)]) (right := [(0x392,0),(0x10400,0)])
    (by kernel_rfl) (by kernel_rfl)

theorem splitOverlap : (Proposal.mk literal.form
    ([(0x391,1)] ++ [(0x392,0),(0x10400,0)])).ok = false := by kernel_rfl

end JsProof.Test262.Unicode.Controls

#print axioms JsProof.Test262.Unicode.opening
#print axioms JsProof.Test262.Unicode.closing
#print axioms JsProof.Test262.Unicode.middle
#print axioms JsProof.Test262.Unicode.join
#print axioms JsProof.Test262.Unicode.frame
#print axioms JsProof.Test262.Unicode.Controls.twoSlices
#print axioms JsProof.Test262.Unicode.Controls.splitOverlap

#print axioms JsProof.Test262.Unicode.Ranges.contains
#print axioms JsProof.Test262.Unicode.Ranges.covers
#print axioms JsProof.Test262.Unicode.Ranges.covers_sound
#print axioms JsProof.Test262.Unicode.idStart
#print axioms JsProof.Test262.Unicode.idContinue
#print axioms JsProof.Test262.Unicode.scalar
#print axioms JsProof.Test262.Unicode.Ordered
#print axioms JsProof.Test262.Unicode.Ordered.member
#print axioms JsProof.Test262.Unicode.Ordered.unique
#print axioms JsProof.Test262.Unicode.consecutive
#print axioms JsProof.Test262.Unicode.expand
#print axioms JsProof.Test262.Unicode.checkRuns
#print axioms JsProof.Test262.Unicode.checkRuns_sound
#print axioms JsProof.Test262.Unicode.start
#print axioms JsProof.Test262.Unicode.follow
#print axioms JsProof.Test262.Unicode.units
#print axioms JsProof.Test262.Unicode.names
#print axioms JsProof.Test262.Unicode.Permitted
#print axioms JsProof.Test262.Unicode.Ordered.distinct
#print axioms JsProof.Test262.Unicode.Ordered.width
#print axioms JsProof.Test262.Unicode.Ordered.names
#print axioms JsProof.Test262.Unicode.fresh
#print axioms JsProof.Test262.Unicode.variables
#print axioms JsProof.Test262.Unicode.Installed
#print axioms JsProof.Test262.Unicode.install
#print axioms JsProof.Test262.Unicode.defineClass
#print axioms JsProof.Test262.Unicode.distinct_fields
#print axioms JsProof.Test262.Unicode.define
#print axioms JsProof.Test262.Unicode.digit
#print axioms JsProof.Test262.Unicode.hex4
#print axioms JsProof.Test262.Unicode.spell
#print axioms JsProof.Test262.Unicode.declarations
#print axioms JsProof.Test262.Unicode.render
#print axioms JsProof.Test262.Unicode.Proposal.ok
#print axioms JsProof.Test262.Unicode.Proposal.text
#print axioms JsProof.Test262.Unicode.Ready
#print axioms JsProof.Test262.Unicode.empty_ready
#print axioms JsProof.Test262.Unicode.Completed
#print axioms JsProof.Test262.Unicode.Executes
#print axioms JsProof.Test262.Unicode.Pass
#print axioms JsProof.Test262.Unicode.certifies
#print axioms JsProof.Test262.Unicode.pass
#print axioms JsProof.Test262.Unicode.Controls.mixed
#print axioms JsProof.Test262.Unicode.Controls.suffix
#print axioms JsProof.Test262.Unicode.Controls.fieldsExample
#print axioms JsProof.Test262.Unicode.Controls.repeated
#print axioms JsProof.Test262.Unicode.Controls.overlaps
#print axioms JsProof.Test262.Unicode.Controls.decreasing
#print axioms JsProof.Test262.Unicode.Controls.punct
#print axioms JsProof.Test262.Unicode.Controls.surrogate
#print axioms JsProof.Test262.Unicode.Controls.beyond
#print axioms JsProof.Test262.Unicode.Controls.empty
#print axioms JsProof.Test262.Unicode.Controls.asciiDigit
#print axioms JsProof.Test262.Unicode.Controls.invalidStart
#print axioms JsProof.Test262.Unicode.Controls.continued
#print axioms JsProof.Test262.Unicode.Controls.noExtraStatement
#print axioms JsProof.Test262.Unicode.Controls.privatePrefix
