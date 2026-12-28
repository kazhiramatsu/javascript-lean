import Test262DescriptorSnapshotRules

/-! Plain and guarded observations share the descriptor semantics.
The only borrowed method supported here is the intrinsic ordinary
hasOwnProperty, with a literal string key. Its diagnostic body must
be present and is never evaluated on a successful path. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorSnapshot
open DescriptorScripts.Parser (Tokens Reader)
open DescriptorRecovery (Block)

abbrev lexAll := SearchScripts.lexAll

def kinds : Lex.Tokens → Tokens
  | ⟨.rp,_,_⟩ :: ⟨.word "verifyProperty",_,true⟩ :: rest =>
    .rp :: .semi :: .word "verifyProperty" :: kinds rest
  | x::xs => x.kind :: kinds xs
  | [] => []

def borrowed : Reader Block
  | .word "if" :: .lp :: .bang :: .word "Object" :: .dot :: .word "prototype" ::
    .dot :: .word "hasOwnProperty" :: .dot :: .word "call" :: .lp :: .word x ::
    .comma :: .text key :: .rp :: .rp :: .lc :: ts => do
    guard (DescriptorScripts.localName x)
    let test := DescriptorScripts.Expr.apply .own (.name x)
      (DescriptorScripts.string key) DescriptorScripts.undef
    return (.plain (.check test),← DescriptorRecovery.diagnostic ts)
  | _ => none

def collect : Nat → Tokens → Option (List Block × List Block)
  | _,[] => some ([],[])
  | 0,_ => none
  | n+1,.semi :: tail => collect n tail
  | n+1,ts => do
    if let some (fn,tail) := DescriptorScripts.Parser.declaration ts then
      let (early,body) ← collect n tail
      return (.plain fn::early,body)
    let (s,tail) ← borrowed ts <|> DescriptorRecovery.statement ts
    let (early,body) ← collect n tail
    return (early,s::body)

def defines : Block → Bool
  | .plain (.act a) => DescriptorRecovery.definition a
  | .attempt .. => true
  | _ => false

def fragment (p : List Block) :=
  p.any defines && p.all DescriptorRecovery.valid

def boundary (ts : Lex.Tokens) :=
  DescriptorScripts.contiguous ts && DescriptorRecovery.restrictedLine ts

def parse (ts : Lex.Tokens) : Option (List Block) := do
  guard (boundary ts)
  let ks := kinds ts
  let (early,body) ← collect ks.length ks
  let p := early ++ body
  guard (fragment p)
  return p

theorem parsed {ts : Lex.Tokens} {p : List Block} (ok : parse ts = some p) :
    boundary ts = true ∧ fragment p = true ∧ ∃ early body,
      collect (kinds ts).length (kinds ts) = some (early,body) ∧ p = early ++ body := by
  obtain ⟨edges,more⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨⟨early,body⟩,read,tail⟩ := Objects.Assign.bind_some_iff.mp more
  obtain ⟨safe,eq⟩ := DescriptorScripts.guard_then.mp tail
  cases eq
  exact ⟨edges,safe,early,body,read,rfl⟩

end JsProof.Test262.DescriptorSnapshot
