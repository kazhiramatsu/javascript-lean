import Test262DescriptorFlowSyntax

/-! Read a complete descriptor Script. The shared reader handles all
ordinary statements. Function declarations are instantiated before
statements, with ordinary initializers left in source order. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorFlow
open DescriptorScripts (Modes Statement)
open DescriptorScripts.Parser (Tokens Reader)

def nextBlock (xs : Tokens) : Option (Block × Tokens) := do
  if let some result := loop xs then return result
  if let some result := guarded xs then return result
  if let some result := invoke xs then return result
  if let some result := failIf xs then return result
  let (s,tail) ← DescriptorScripts.Parser.statement xs
  return (.plain s,tail)

def collect : Nat → Tokens → Option (List Block × List Block)
  | _, [] => some ([],[])
  | 0,_ => none
  | n+1,xs => do
    if let some (d,tail) := DescriptorScripts.Parser.declaration xs then
      let (hoist,p) ← collect n tail
      return (.plain d :: hoist,p)
    let (s,tail) ← nextBlock xs
    let (hoist,p) ← collect n tail
    return (hoist,s :: p)

def added : Block → Bool
  | .plain _ => false
  | _ => true

def observes : Block → Bool
  | .plain s => DescriptorScripts.observes s
  | .loop .. => false
  | _ => true

def safe (p : List Block) := p.any added

def obligation (p : List Block) := p.any observes

def parse (ts : Lex.Tokens) : Option (List Block) := do
  guard (DescriptorScripts.contiguous ts)
  let (hoist,p) ← collect ts.length (ts.map Lex.Token.kind)
  let all := hoist ++ p
  guard (safe all)
  return all

theorem parsed {ts : Lex.Tokens} {p : List Block} (ok : parse ts = some p) :
    DescriptorScripts.contiguous ts = true ∧ safe p = true := by
  obtain ⟨boundary,next⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨⟨_,_⟩,_,last⟩ := Objects.Assign.bind_some_iff.mp next
  obtain ⟨included,eq⟩ := DescriptorScripts.guard_then.mp last
  cases eq
  exact ⟨boundary,included⟩

def accepts (strict helper : Bool) (p : List Block) : Bool :=
  (run strict helper (start p) p).isSome

def Completes (strict helper : Bool) (p : List Block) : Prop :=
  safe p = true ∧ obligation p = true ∧ ∃ t, Executes strict helper (start p) p t

theorem accepts_iff {strict helper : Bool} {p : List Block} :
    accepts strict helper p = true ↔ ∃ t, Executes strict helper (start p) p t := by
  unfold accepts
  constructor
  · intro yes
    cases hit : run strict helper (start p) p with
    | none => rw [hit] at yes;cases yes
    | some t => exact ⟨t,run_iff.mp hit⟩
  · rintro ⟨t,ran⟩
    rw [run_iff.mpr ran]
    rfl

end JsProof.Test262.DescriptorFlow
