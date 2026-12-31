import Test262FunctionHeritageRead

/-! Both brands are admissible as the right operand. Omitting the replacement is observable for the parent but preserves membership in the child. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionHeritage
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)

def field (k : Which) : List Lexeme :=
  [.word "Y",.dot,.word "widget",.dot,.word k.title]

def declarations (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "actual",.semi,.word "var",.word "expect",.semi,
    .word "var",.word "Y",.eq,.lc,.word "widget",.colon,.lc,.rc,.rc,.semi] (← startOf ts)
  let t ← take (field .base ++ [.eq,.word "function",.lp,.rp,.lc,.rc,.semi]) t
  take (field .child ++ [.eq,.word "function",.lp,.word "A",.rp,.lc,
    .word "this",.dot,.word "data",.eq,.word "A",.semi,.rc,.semi]) t

def replacement (ts : Tokens) : Option Tokens :=
  take (field .child ++ [.dot,.word "prototype",.eq,.word "new"] ++ field .base ++
    [.lp,.rp,.semi]) ts

def parse (ts : Tokens) : Option Program := do
  let t ← declarations ts
  let step := replacement t
  let t ← take ([.word "var",.word "J",.eq,.word "new"] ++ field .child ++
    [.lp,.lb,.rb,.rp,.semi,.word "actual",.eq,.word "J",.word "instanceof"]) (step.getD t)
  let (k,t) ← if let some t := take (field .base) t then pure (Which.base,t)
      else do pure (Which.child,← take (field .child) t)
  let (v,t) ← truth (← take [.semi,.word "expect",.eq] t)
  assertion (← take [.semi] t)
  return ⟨step.isSome,k,v⟩

theorem parent_changes :
    run ⟨false,.base,false⟩ = some false ∧ run ⟨true,.base,false⟩ = some true :=
  ⟨by rfl',by rfl'⟩

theorem remains_child (enabled expected : Bool) :
    run ⟨enabled,.child,expected⟩ = some true := by
  cases enabled <;> rfl'

end JsProof.Test262.FunctionHeritage
