import Test262RegExpUnitSegments

/-! Same full parser, 128-row bound and verification relation as
the four-cut adapter. Only the number of lexical checkpoints varies. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 32000
namespace JsProof.Test262.RegExpUnitEscape
open RegExpTemplateSegments (Segment Words All Seen projected words sources)
open RegExpRawUnits (Row Ticket root)
open RegExpNameParts (Spells)
open RegExpDynamicChecks (checks)
open Objects.RegExpBadFixed (rejects)
open Values (Text)

def SegmentedPass (strict : Bool) (effective : String) :=
  ∃ ss ts p, LexedWith (RegExpTemplateSegments.lex ss) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_segments {src header body : String}
    (bs : List Block) (tail : List Segment) (es : List Text)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (linked : Spells (sources (parts bs tail)) body)
    (lexed : All true 0 (parts bs tail))
    (trace : Segments tail es 128 root bs)
    (nonempty : (!(statements bs).isEmpty && !es.isEmpty) = true)
    (throws : es.all (checks rejects) = true)
    (strict : Bool) : SegmentedPass strict (script strict src) := by
  obtain ⟨ts,read,restricted,kind⟩ := RegExpTemplateSegments.tokens linked lexed
  refine ⟨_,ts,⟨statements bs,es⟩,lexedWith _ bind comment read strict,?_,
    verified (begin_ok _ trace.checked throws)⟩
  have allowed : guard (RegExpArrowScan.permitted ts = true) = some () := by rw [restricted];rfl
  exact Objects.Assign.bind_some_iff.mpr ⟨_,allowed,Objects.Assign.bind_some_iff.mpr
    ⟨_,kind.symm ▸ trace.parsed,Objects.Assign.bind_some_iff.mpr
      ⟨_,show guard ((!(statements bs).isEmpty && !es.isEmpty) = true) = some () from by
        rw [nonempty];rfl,rfl⟩⟩⟩

end JsProof.Test262.RegExpUnitEscape
