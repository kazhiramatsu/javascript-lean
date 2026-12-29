import Test262DynamicLookupTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DynamicLookup
open BoundInvocation (Reader Input scalar)
open PrototypeGuards (consume lines)
open PrototypeGlobals (finish)
open JsProof.Test262.Runtime (Tokens)

def expectReference : Reader Statement
  | .word name :: .lp :: .rp :: .semi :: ts => do
    guard (BoundInvocation.identifier name)
    let .str _ :: .rp :: .semi :: .rc :: .word "catch" :: .lp :: .word binder :: tail ←
      consume [.word "throw",.word "new",.word "Test262Error",.lp] ts | none
    guard (BoundInvocation.identifier binder)
    let body ← consume [.rp,.lc,.word "assert",.lp,.word binder,.word "instanceof",
      .word "ReferenceError"] tail
    let .rc :: rest ← finish body | none
    return (.catches name,rest)
  | _ => none

def conditional : Reader Statement
  | .word dest :: .bang :: .str expected :: .both :: .word owner :: .dot :: .word k :: ts => do
    guard (BoundInvocation.identifier dest && BoundInvocation.identifier owner &&
      BoundInvocation.identifier k)
    let .str _ :: .rp :: .semi :: .rc :: rest ← consume [.same,.word "undefined",.rp,.lc,
      .word "throw",.word "new",.word "Test262Error",.lp] ts | none
    return (.unless dest expected owner k,rest)
  | _ => none

def statement : Reader Statement
  | .word "var" :: .word name :: .eq :: ts => do
    guard (BoundInvocation.identifier name)
    let (e,.semi :: rest) ← term ts | none
    return (.variable name e,rest)
  | .word "this" :: .dot :: .word k :: .eq :: ts => do
    guard (BoundInvocation.identifier k)
    let (d,.semi :: rest) ← scalar ts | none
    return (.property k d,rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (e,.comma :: tail) ← term ts | none
    let (d,more) ← scalar tail
    return (.same e d,← finish more)
  | .word "try" :: .lc :: ts => expectReference ts
  | .word "if" :: .lp :: .word "this" :: .dot :: ts => conditional ts
  | _ => none

def scriptTerms : Nat → Input → Option Program
  | _, [] => some []
  | 0, _ => none
  | n+1, ts => do
    let (s,rest) ← statement ts
    return s :: (← scriptTerms n rest)

def observes : Statement → Bool
  | .same .. | .catches .. | .unless .. => true
  | _ => false

def creates : Statement → Bool
  | .variable _ (.make ..) | .same (.make ..) _ => true
  | _ => false

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  let xs ← scriptTerms ts.length (ts.map Runtime.Token.lexeme)
  guard (xs.any observes && xs.any creates)
  return xs

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    lines ts = true ∧ scriptTerms ts.length (ts.map Runtime.Token.lexeme) = some p ∧
    p.any observes = true ∧ p.any creates = true := by
  obtain ⟨clean,rest⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨xs,step,tail⟩ := Objects.Assign.bind_some_iff.mp rest
  obtain ⟨both,eq⟩ := DescriptorScripts.guard_then.mp tail
  cases eq
  exact ⟨clean,step,Bool.and_eq_true_iff.mp both⟩

end JsProof.Test262.DynamicLookup
