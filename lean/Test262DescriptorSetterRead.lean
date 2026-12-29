import Test262DescriptorSetterRun

/-! Preserve the existing descriptor function reader when available.
Additional callback declarations bind closures before the ordinary
statements. Setter assignments require static keys and simple RHSs. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorSetter
open DescriptorScripts.Parser (Tokens Reader)
open DescriptorCallbacks (simple staticKey binding)
open DescriptorFlow (Block)

abbrev lexAll := SearchScripts.lexAll

def method : Reader Command
  | .word "function" :: .word x :: ts => do
    guard (binding x)
    let (m,rest) ← DescriptorCallbacks.method ts
    guard (!m.writes.isEmpty)
    return (.callback (.method x m),rest)
  | _ => none

def action : Block → Option Command
  | .plain (.act (.write (.name x) k v)) => do
    guard (binding x && staticKey k && simple v)
    return .callback (.write x k v)
  | .plain (.act (.write ..)) => none
  | .plain (.act (.evaluate e)) => some (.base (.plain (.act (.evaluate e))))
  | .plain (.act ..) | .plain (.invocation ..) | .plain (.caught ..) => none
  | .plain s => some (.base (.plain s))
  | .failIf e => some (.base (.failIf e))
  | _ => none

def next : Reader Command := fun xs => do
  if let some (b,tail) := DescriptorDiagnostic.failIf xs then
    return (← action b,tail)
  let (b,tail) ← DescriptorFlow.nextBlock xs
  return (← action b,tail)

def collect : Nat → Tokens → Option (Program × Program)
  | _,[] => some ([],[])
  | 0,_ => none
  | n+1,xs => do
    if let some (d,tail) := DescriptorScripts.Parser.declaration xs then
      let (hoist,p) ← collect n tail
      return (.base (.plain d)::hoist,p)
    if let some (c,tail) := method xs then
      let (hoist,p) ← collect n tail
      return (c::hoist,p)
    let (b,tail) ← next xs
    let (hoist,p) ← collect n tail
    return (hoist,b::p)

def closure : Command → Bool
  | .callback (.method ..) => true
  | _ => false

def write : Command → Bool
  | .callback (.write ..) => true
  | _ => false

def observed : Command → Bool
  | .base b => DescriptorFlow.observes b
  | _ => false

def parse (ts : Lex.Tokens) : Option Program := do
  guard (DescriptorScripts.contiguous ts)
  let (hoist,p) ← collect ts.length (ts.map Lex.Token.kind)
  guard (hoist.any closure && p.any write && p.any observed)
  return hoist ++ p

theorem parsed {ts p} (ok : parse ts = some p) :
    DescriptorScripts.contiguous ts = true ∧ ∃ ds ss,
      collect ts.length (ts.map Lex.Token.kind) = some (ds,ss) ∧
      ds.any closure = true ∧ ss.any write = true ∧ ss.any observed = true ∧ p = ds ++ ss := by
  obtain ⟨intact,next⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨⟨ds,ss⟩,read,last⟩ := Objects.Assign.bind_some_iff.mp next
  obtain ⟨both,last⟩ := DescriptorScripts.guard_then.mp last
  obtain ⟨both,checks⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨decl,assign⟩ := Bool.and_eq_true_iff.mp both
  exact ⟨intact,ds,ss,read,decl,assign,checks,(Option.some.inj last).symm⟩

end JsProof.Test262.DescriptorSetter
