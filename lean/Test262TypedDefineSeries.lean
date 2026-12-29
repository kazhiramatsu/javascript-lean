import Test262TypedDefineSeriesRules
import Test262TypedDefineSeriesRead
import Test262IteratorFragments

/-! Each line partition ends after a complete production, with no
restricted expression or quoted literal crossing the boundary. A
single grouped validation covers the whole ordered list. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedDefineSeries
open IteratorFragments

structure Certificate (body : String) where
  tree : Chunk readPiece true body
  program : Program
  parse : grouped tree.items = some program
  accepted : check program = true

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header body items p, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ Spells readPiece true items body ∧
    grouped items = some p ∧ Verified p

theorem pass {src header body : String} (cert : Certificate body)
    (joined : src = header ++ body) (comment : headerOK header = true)
    (strict : Bool) : Pass strict (script strict src) :=
  ⟨header,body,_,_,congrArg (script strict) joined,comment,
    cert.tree.source,cert.parse,verified cert.accepted⟩

end JsProof.Test262.TypedDefineSeries
