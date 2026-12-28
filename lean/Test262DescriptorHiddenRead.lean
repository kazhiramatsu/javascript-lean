import Test262DescriptorHiddenRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorHidden
open DescriptorScripts (localName)
open DescriptorScripts.Parser (Reader Tokens)
abbrev lexAll := SearchScripts.lexAll

def statement : Reader Item
  | .word "for" :: .lp :: .word "var" :: .word x :: .word "in" :: .word obj ::
    .rp :: .lc :: ts => do
    guard (localName x && localName obj)
    let (.same true (.name test) (.scalar (.constant (.text key))),.rc :: rest)
      ← DescriptorScripts.Parser.statement ts | none
    guard (x == test)
    return (.loop x obj key,rest)
  | ts => do
    let (s,rest) ← DescriptorScripts.Parser.statement ts
    return (.regular s,rest)

def sequence : Nat → Tokens → Option (List Item)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,rest) ← statement ts
    return x :: (← sequence n rest)

def parse (tokens : Lex.Tokens) : Option (List Item) := do
  guard (DescriptorScripts.contiguous tokens)
  let p ← sequence tokens.length (tokens.map Lex.Token.kind)
  guard (safe p)
  return p

theorem accepted_scope (ok : parse tokens = some p) :
    DescriptorScripts.contiguous tokens = true ∧ safe p = true := by
  obtain ⟨boundary,more⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨_,_,last⟩ := Objects.Assign.bind_some_iff.mp more
  obtain ⟨valid,done⟩ := DescriptorScripts.guard_then.mp last
  cases done
  exact ⟨boundary,valid⟩

end JsProof.Test262.DescriptorHidden
