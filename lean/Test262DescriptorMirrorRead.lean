import Test262DescriptorMirrorTerms

set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorMirror
open DescriptorScripts.Parser (Tokens Reader statement)

def one (ts : Tokens) : Option (Item × Tokens) := do
  if let some item := saved ts then return item
  if let some item := assertion ts then return item
  if let .word "assert" :: .dot :: .word "sameValue" :: .lp :: .bang :: .bang :: more := ts then
    let .word obj :: .dot :: .word prop :: .comma :: rest := more | none
    guard (DescriptorScripts.localName obj)
    let e : Term := .member (.name obj) (DescriptorScripts.string (Assignments.ascii prop))
    let (v,tail) ← SearchScripts.Parser.scalar rest
    return (.regular (.same false (.negative (.negative e)) (.scalar v)),← close tail)
  let (s,rest) ← statement ts
  return (.regular s,rest)

def collect : Nat → Tokens → Option (List Item)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (s,rest) ← one ts
    return s::(← collect n rest)

def parse (ts : Lex.Tokens) : Option (List Item) := do
  guard (DescriptorScripts.contiguous ts)
  let p ← collect ts.length (ts.map Lex.Token.kind)
  guard (selected p)
  return p

theorem parsed {ts p} (ok : parse ts = some p) :
    DescriptorScripts.contiguous ts = true ∧
    collect ts.length (ts.map Lex.Token.kind) = some p ∧ selected p = true := by
  obtain ⟨first,tail⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨items,read,valid⟩ := Objects.Assign.bind_some_iff.mp tail
  obtain ⟨use,eq⟩ := DescriptorScripts.guard_then.mp valid
  cases eq
  exact ⟨first,read,use⟩

end JsProof.Test262.DescriptorMirror
