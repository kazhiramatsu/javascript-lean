import Test262DescriptorFlow

/-! Diagnostic expressions on a failed guard are never evaluated in
successful runs. Parse their operators and balanced operands, require
the branch to throw, and use DescriptorFlow's false-guard rule. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorDiagnostic
open DescriptorScripts (localName)
open DescriptorScripts.Parser (Tokens Reader)
open DescriptorFlow (Block)
open Objects.Assign (bind_some_iff)

abbrev lexAll := SearchScripts.lexAll
abbrev Program := List Block

def name : Tokens → Option Tokens
  | .word x :: .rp :: .semi :: .rc :: rest => do
    guard (localName x)
    return rest
  | .word "Object" :: .dot :: .word "isExtensible" :: .lp :: .word x :: .rp ::
      .rp :: .semi :: .rc :: rest
  | .word "JSON" :: .dot :: .word "stringify" :: .lp :: .word x :: .rp ::
      .rp :: .semi :: .rc :: rest => do
    guard (localName x)
    return rest
  | _ => none

def failIf : Reader Block
  | .word "if" :: .lp :: xs => do
    let (e,.rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: .text _ :: .sign false :: tail) ← DescriptorScripts.Parser.expr xs | none
    return (.failIf e,← name tail)
  | _ => none

def collect : Nat → Tokens → Option (Bool × Program × Program)
  | _,[] => some (false,[],[])
  | 0,_ => none
  | n+1,xs => do
    if let some (d,tail) := DescriptorScripts.Parser.declaration xs then
      let (new,hoist,p) ← collect n tail
      return (new,.plain d::hoist,p)
    if let some (b,tail) := failIf xs then
      let (_,hoist,p) ← collect n tail
      return (true,hoist,b::p)
    let (b,tail) ← DescriptorFlow.nextBlock xs
    let (new,hoist,p) ← collect n tail
    return (new,hoist,b::p)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (DescriptorScripts.contiguous ts)
  let (true,hoist,p) ← collect ts.length (ts.map Lex.Token.kind) | none
  return hoist ++ p

theorem parsed {ts p} (ok : parse ts = some p) :
    DescriptorScripts.contiguous ts = true ∧ ∃ ds ss,
      collect ts.length (ts.map Lex.Token.kind) = some (true,ds,ss) ∧ p = ds ++ ss := by
  obtain ⟨intact,next⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨⟨added,ds,ss⟩,read,last⟩ := bind_some_iff.mp next
  cases added with
  | false => cases last
  | true => exact ⟨intact,ds,ss,read,(Option.some.inj last).symm⟩

def check (p : Program) := DescriptorFlow.check .both true p
def Verified (p : Program) := ∀ strict, DescriptorFlow.Completes strict true p

theorem verified {p} (ok : check p = true) : Verified p := by
  intro strict
  exact DescriptorFlow.check_iff.mp ok strict (by cases strict <;> rfl)

end JsProof.Test262.DescriptorDiagnostic
