import Test262PrototypeGlobalsTerms

/-! Catch-and-rethrow is accepted only around an assertion that returns
normally. A throw cannot satisfy that assertion by entering the handler.
Explicit semicolons are required at all statement boundaries. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeGlobals
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Reader Input)
abbrev lexAll := BoundInvocation.lexAll

def lines : Tokens → Bool
  | ⟨.word "throw",_⟩ :: ⟨_,true⟩ :: _ => false
  | _ :: rest => lines rest
  | [] => true

def initializer : Reader Expression
  | .word "this" :: .dot :: .word x :: tail => do
    guard (rootName x)
    return (.atom (.path ⟨x,[]⟩),tail)
  | ts => expression ts

def command : Reader Statement
  | .word "var" :: .word x :: .semi :: tail => do
    guard (BoundInvocation.identifier x)
    return (.alias x (.atom (.scalar .undef)),tail)
  | .word "var" :: .word x :: .eq :: ts => do
    guard (BoundInvocation.identifier x)
    let (e,.semi :: tail) ← initializer ts | none
    return (.alias x e,tail)
  | .word "assert" :: ts => assertion ts
  | .word "try" :: .lc :: .word "assert" :: ts => do
    let (a,.rc :: .word "catch" :: .lp :: .word error :: .rp :: .lc ::
      .word "throw" :: .word "new" :: .word "Test262Error" :: .lp ::
      .str _ :: .plus :: .word used :: .rp :: .semi :: .rc :: rest) ← assertion ts | none
    guard (BoundInvocation.identifier error && used == error)
    return (a,rest)
  | .word owner :: .dot :: .word "prototype" :: .dot :: .word x :: .eq :: ts => do
    guard (rootName owner)
    let (v,.semi :: tail) ← operand ts | none
    return (.put ⟨owner,["prototype"]⟩ (Assignments.ascii x) v,tail)
  | _ => none

def code : Nat → Input → Option (List Statement)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (s,rest) ← command ts
    return s :: (← code n rest)

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  return ⟨← code ts.length (ts.map Runtime.Token.lexeme)⟩

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    lines ts = true ∧ code ts.length (ts.map Runtime.Token.lexeme) = some p.code := by
  obtain ⟨safe,rest⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨xs,readIt,eq⟩ := Objects.Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨safe,readIt⟩

end JsProof.Test262.PrototypeGlobals
