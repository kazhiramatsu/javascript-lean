import Test262DescriptorBagTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.DescriptorBag
open BoundInvocation (Input Reader)

-- Source definitions must avoid hidden intrinsic slots. The destination
-- is always a fresh plain object. In particular, checking whether a
-- source's non-enumerable length was copied is a supported observation.
-- Keep Object.prototype names excluded from ordinary value reads.
def member (ctx : Context) (asType : Bool) : Reader Query
  | .word who :: .dot :: .word prop :: ts => do
    let k := Assignments.ascii prop
    guard (who == ctx.destination && DescriptorScripts.ordinaryName k)
    return (.read (.string k) asType,ts)
  | _ => none

def observation (ctx : Context) : Reader Query
  | .word x :: .dot :: .word "hasOwnProperty" :: .lp :: .str k :: .rp :: ts => do
    guard (x == ctx.destination && DescriptorScripts.ordinaryName k)
    return (.own (.string k),ts)
  | .word "typeof" :: ts => member ctx true ts
  | .word x :: .dot :: ts => member ctx false (.word x :: .dot :: ts)
  | .word x :: ts => do
    guard (decide (ctx.flag = some x))
    return (.flag,ts)
  | _ => none

def close : Input → Option Input
  | .rp :: .semi :: ts | .comma :: .str _ :: .rp :: .semi :: ts => some ts
  | _ => none

def claim (ctx : Context) : Reader Claim
  | .word "assert" :: .lp :: ts => do
    let (q,tail) ← observation ctx ts
    match q with
    | .flag | .own _ => return (⟨q,.flag true⟩,← close tail)
    | .read .. => none
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (q,.comma :: more) ← observation ctx ts | none
    let (v,tail) ← BoundInvocation.scalar more
    return (⟨q,v⟩,← close tail)
  | _ => none

def assertions (ctx : Context) : Nat → Input → Option (List Claim)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (c,rest) ← claim ctx ts
    return c :: (← assertions ctx n rest)

def parse (ts : Runtime.Tokens) : Option Program := do
  guard (BoundInvocation.safeReturn ts)
  let (ctx,rest) ← start (ts.map Runtime.Token.lexeme)
  let (setup,more) ← plan ctx rest
  let claims ← assertions ctx 32 more
  guard (!claims.isEmpty)
  return ⟨setup,claims⟩

theorem parsed {ts p} (ok : parse ts = some p) :
    BoundInvocation.safeReturn ts = true ∧ p.claims.isEmpty = false := by
  unfold parse at ok
  obtain ⟨safe,ok⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨claims,eq⟩ := DescriptorScripts.guard_then.mp ok
  rw [Bool.not_eq_true'] at claims
  cases eq
  exact ⟨safe,claims⟩

end JsProof.Test262.DescriptorBag
