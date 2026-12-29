import Test262HTMLDDAOperatorsLex

/-! Only an optional declaration prefix followed by one or more
assertions or guarded throw statements. assert requires the Boolean
true and therefore becomes SameValue with that literal. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAOperators
open BoundInvocation (Input Reader)
open PrototypeGuards (lines consume)
open JsProof.Test262.Runtime (Tokens)

def declarations : Nat → Reader Bindings
  | n+1,.word "var" :: .word x :: .eq :: t => do
    guard (permitted x)
    let (a,.semi :: t) ← atom t | none
    let (rest,t) ← declarations n t
    return ((x,a)::rest,t)
  | _,t => some ([],t)

def command : Reader Command
  | .word "assert" :: .lp :: t => do
    let (e,t) ← expression t
    return (.assertion e (.literal (.flag true)),← PrototypeGlobals.finish t)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: t => do
    let (e,.comma :: t) ← expression t | none
    let (a,t) ← atom t
    return (.assertion e a,← PrototypeGlobals.finish t)
  | .word "if" :: .lp :: t => do
    let (a,t) ← atom t
    let .str _ :: t ← consume [.rp,.lc,.word "throw",.word "new",.word "Test262Error",.lp] t | none
    let .word s :: .eq :: t ← consume [.rp,.semi,.rc,.word "else",.lc] t | none
    guard (permitted s)
    let (b,.semi :: .rc :: t) ← atom t | none
    return (.throwIf a s b,t)
  | _ => none

def commands : Nat → Input → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (c,t) ← command ts
    return c :: (← commands n t)

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  let (bs,t) ← declarations 12 (ts.map Runtime.Token.lexeme)
  guard (BoundInvocation.distinct (bs.map Prod.fst))
  let c::cs ← commands 24 t | none
  return ⟨bs,c::cs⟩

theorem restricted {ts p} (ok : parse ts = some p) : lines ts = true := by
  unfold parse at ok
  obtain ⟨_,valid,_⟩ := Objects.Assign.bind_some_iff.mp ok
  exact GeneratorMeta.guarded valid

end JsProof.Test262.HTMLDDAOperators
