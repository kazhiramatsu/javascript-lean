import Test262RegExpNameMatchBlocks

/-! The block certificate recovers the whole Script parser and
executor. Slice-local eligibility is never an alternative to complete
parsing, source equality and verification of the original program. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameParts
open RegExpNameMatch (Header beginScript rows parse check verified Verified)

variable {intro : Slice} {d : Header} {bs : List Block}

theorem whole (head : Opening intro d) (valid : Chain d (start d) bs)
    (nonempty : (tokens (bs.map Block.source)).isEmpty = false) :
    parse (tokens (intro :: bs.map Block.source)) = some ⟨d,body bs⟩ := by
  let ts := tokens (bs.map Block.source)
  have opening : RegExpNameMatch.Parser.header (intro.tokens ++ ts) = some (d,ts) :=
    congrFun head.header ts
  rw [parse,tokens,opening]
  dsimp only [Bind.bind,Option.bind]
  unfold ts
  rw [nonempty,valid.parsed valid.room]
  rfl

theorem checked (head : Opening intro d) (valid : Chain d (start d) bs) :
    check ⟨d,body bs⟩ = true := by
  obtain ⟨_,done⟩ := valid.executed
  dsimp only [check]
  rw [head.ready,Option.bind_some,done]
  rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ss ts p, LexedWith (lex ss) strict effective ts ∧
    parse ts = some p ∧ Verified strict p

theorem pass_parts {src header source : String} {strict : Bool}
    (bind : src = header ++ source) (comment : headerOK header = true)
    (spelling : Spells ((intro :: bs.map Block.source).map Slice.text) source)
    (head : Opening intro d) (valid : Chain d (start d) bs)
    (nonempty : (tokens (bs.map Block.source)).isEmpty = false) :
    Pass strict (script strict src) :=
  ⟨_,_,_,lexedWith _ bind comment (validated spelling (.next head.source valid.covered)) strict,
    whole head valid nonempty,verified (checked head valid) strict⟩

end JsProof.Test262.RegExpNameParts
