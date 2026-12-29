import Test262DescriptorRecoverySyntax

set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorRecovery
open DescriptorScripts.Parser (Reader Tokens)
abbrev lexAll := SearchScripts.lexAll

def statement : Reader Block
  | .word "try" :: .lc :: ts => do
    let (actions,.word "catch" :: .lp :: .word caught :: .rp :: .lc :: body)
      ← protectedPart ts.length ts | none
    guard (DescriptorScripts.localName caught)
    let (handler,tail) ← recovery caught body.length body
    return (.attempt actions handler,tail)
  | ts => do
    let (s,tail) ← plain ts
    return (.plain s,tail)

def collect : Nat → Tokens → Option (List Block × List Block)
  | _,[] => some ([],[])
  | 0,_ => none
  | n+1,.semi :: tail => collect n tail
  | n+1,ts => do
    if let some (fn,tail) := DescriptorScripts.Parser.declaration ts then
      let (early,body) ← collect n tail
      return (.plain fn :: early,body)
    let (s,tail) ← statement ts
    let (early,body) ← collect n tail
    return (early,s::body)

def parse (ts : Lex.Tokens) : Option (List Block) := do
  guard (DescriptorScripts.contiguous ts && restrictedLine ts)
  let (early,body) ← collect ts.length (ts.map Lex.Token.kind)
  let p := early ++ body
  guard (safe p)
  return p

theorem accepted_scope (ok : parse ts = some p) :
    DescriptorScripts.contiguous ts = true ∧ restrictedLine ts = true ∧ safe p = true := by
  obtain ⟨boundary,more⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨⟨_,_⟩,_,last⟩ := Objects.Assign.bind_some_iff.mp more
  obtain ⟨valid,done⟩ := DescriptorScripts.guard_then.mp last
  cases done
  exact ⟨(Bool.and_eq_true_iff.mp boundary).1,(Bool.and_eq_true_iff.mp boundary).2,valid⟩

end JsProof.Test262.DescriptorRecovery
