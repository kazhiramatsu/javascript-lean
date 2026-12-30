import Test262RegExpUGrammarSegments

/-! The original parser, execution relation and eval permissions with
the source and token fragment checks of RegExpTemplateSegments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
namespace JsProof.Test262.RegExpUGrammar
open RegExpTemplateSegments (All words sources)
open RegExpRawUnits (root)
open RegExpNameParts (Spells)

def SegmentedPass (strict : Bool) (effective : String) :=
  ∃ ss ts p, LexedWith (RegExpTemplateSegments.lex ss) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_segments {src header body : String}
    (bs : List Block) (bind : src = header ++ body) (comment : headerOK header = true)
    (linked : Spells (sources (parts bs)) body)
    (lexed : All true 0 (parts bs)) (trace : Segments 128 root bs)
    (nonempty : (words (parts bs)).isEmpty = false)
    (strict : Bool) : SegmentedPass strict (script strict src) := by
  obtain ⟨ts,read,restricted,kind⟩ := RegExpTemplateSegments.tokens linked lexed
  have used : ts.isEmpty = false := by
    cases ts with
    | nil => rw [← kind] at nonempty;cases nonempty
    | cons => rfl
  refine ⟨_,ts,statements bs,lexedWith _ bind comment read strict,?_,
    verified (begin_ok _ trace.checked)⟩
  have allowed : guard ((!ts.isEmpty && RegExpArrowScan.permitted ts) = true) =
      some () := by rw [used,restricted];rfl
  rw [parse,allowed,kind]
  exact trace.parsed

end JsProof.Test262.RegExpUGrammar
