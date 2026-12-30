import Test262SmEvalSyntaxCaught

/-!
PerformEval always parses a Script. An ordinary identifier followed by a number on a new line may trigger semicolon insertion and is deliberately excluded. A strict yield is reserved independently. No identifiers can replace the literal eval source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmEvalSyntax
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

abbrev lex := HarnessSelf.lex

inductive Fault where
  | awaitOperand | yieldOperand | forOutside | secondAwait
  deriving Repr, DecidableEq, Lean.ToExpr

def classify : Tokens → Option Fault
  | [⟨.word "await",_⟩,⟨.number _,false⟩] => some .awaitOperand
  | [⟨.word "yield",_⟩,⟨.number _,false⟩] => some .yieldOperand
  | ⟨.word "for",_⟩::⟨.word "await",_⟩::ts => do
      let [] ← take [.lp,.word "let",.word "x",.word "of",.lb,.rb,.rp,.lc,.rc] ts | none
      pure .forOutside
  | ⟨.word "async",_⟩::⟨.word "function",false⟩::ts => do
      let [] ← take [.word "f",.lp,.rp,.lc,.word "for",.word "await",.word "await",.lp,
        .word "let",.word "x",.word "of",.lb,.rb,.rp,.lc,.rc,.rc] ts | none
      pure .secondAwait
  | _ => none

def diagnose (s : Text) := (AnnexConflict.rescan s).bind classify
def invalid (s : Text) := (diagnose s).isSome

def Recovered (s : Text) :=
  ∃ ts f, AnnexConflict.Recovered s ts ∧ AnnexConflict.rescan s = some ts ∧ classify ts = some f

theorem recovered_iff : invalid s = true ↔ Recovered s := by
  constructor
  · intro yes
    rw [invalid,diagnose] at yes
    cases scan : AnnexConflict.rescan s with
    | none => rw [scan] at yes;cases yes
    | some ts =>
      rw [scan,Option.bind_some] at yes
      cases read : classify ts with
      | none => rw [read] at yes; cases yes
      | some f => exact ⟨ts,f,AnnexConflict.rescan_sound scan,scan,read⟩
  · rintro ⟨ts,f,_,scan,read⟩
    rw [invalid,diagnose,scan,Option.bind_some,read];rfl

theorem no_asi (n : Nat) (before : Bool) :
    classify [⟨.word "await",before⟩,⟨.number n,true⟩] = none ∧
    classify [⟨.word "yield",before⟩,⟨.number n,true⟩] = none := ⟨rfl,rfl⟩

structure Test where
  code : Text
  arrow : Bool
  label : Option Text
  deriving Repr, Lean.ToExpr

structure Program where
  summary : Option (Nat × Text)
  assertions : List Test
  deriving Repr, Lean.ToExpr

namespace Decode

def heading (ts : Tokens) : Option (Option (Nat × Text) × Tokens) := do
  if let some t := take [.word "var",.word "BUGNUMBER",.eq] ts then
    let (n,t) ← numberToken t
    let (s,t) ← textToken (← take [.semi,.word "var",.word "summary",.eq] t)
    return (some (n,s),← take [.semi] t)
  pure (none,ts)

def assertion (ts : Tokens) : Option (Test × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma] ts
  if let some t := take [.word "function",.lp,.rp,.lc,.word "eval",.lp] t then
    let (code,t) ← textToken t
    return (⟨code,false,none⟩,← take [.rp,.semi,.rc,.rp,.semi] t)
  let t ← tight (← take [.lp,.rp] t)
  let (code,t) ← textToken (← take [.arrow,.word "eval",.lp] t)
  let (msg,t) ← textToken (← take [.rp,.comma] t)
  pure (⟨code,true,some msg⟩,← take [.rp,.semi] t)

def rest : Nat → Tokens → Option (List Test)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (a,t) ← assertion ts
    pure (a::(← rest n t))

end Decode

def parse (ts : Tokens) : Option Program := do
  let (headings,t) ← Decode.heading ts
  let assertions ← Decode.rest 12 t
  guard (!assertions.isEmpty)
  pure ⟨headings,assertions⟩

end JsProof.Test262.SmEvalSyntax
