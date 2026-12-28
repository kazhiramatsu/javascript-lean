import Test262RegExpNameMatchTerms

/-! Complete Script parsing with a fuel budget supplied only by
the number of input tokens. No observation or assignment is skipped. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameMatch
abbrev lexAll := RegExpNameScan.lexAll
open RegExpNameScan (Tokens)

def rows (h : Header) : Nat → Tokens → Option (List Statement)
  | _,[] => some []
  | n+1,ts => do
    let (x,tail) ← Parser.statement h ts
    return x :: (← rows h n tail)
  | _,_ => none

def parse (ts : Tokens) : Option Program := do
  let (h,rest) ← Parser.header ts
  guard (!rest.isEmpty)
  return ⟨h,← rows h rest.length rest⟩

theorem parsed (ok : parse ts = some p) : ∃ rest,
    Parser.header ts = some (p.header,rest) ∧ rest.isEmpty = false ∧
    rows p.header rest.length rest = some p.body := by
  obtain ⟨⟨d,rest⟩,head,more⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨_,notEmpty,last⟩ := Objects.Assign.bind_some_iff.mp more
  obtain ⟨_,seen,done⟩ := Objects.Assign.bind_some_iff.mp last
  cases done
  cases empty : rest.isEmpty with
  | false => exact ⟨rest,head,empty,seen⟩
  | true => rw [empty] at notEmpty;cases notEmpty

end JsProof.Test262.RegExpNameMatch
