import Test262DirectiveEvalProgram

/-!
Complete outer forms, including assertion counts, literal messages,
identifier spellings and the exact nesting of the call sites.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DirectiveEval
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take different)
open Directive (Body effective localMode key number leading active_iff textMessage)
open EvalResult (Site Decoded Engine Performs perform perform_iff)



abbrev lex := WhiteLex.lex

def construct (ts : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "var",.word "funObj",.eq,.word "new",.word "Function",.lp,.str [97],.comma] ts
  let (v,t) ← string t
  return (v,← take [.rp,.semi,.word "funObj",.lp,.rp,.semi] t)

def thrown (ts : Tokens) : Option Program := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,
    .word "function",.lp,.rp,.lc] ts
  let (head,t) ← leading t
  let (built,v,t) ← match construct t with
    | some (v,t) => pure (true,v,t)
    | none => do
      let (v,t) ← evalCall t
      pure (false,v,t)
  let [] ← take [.rc,.rp,.semi] t | none
  if built then return .generated head v .raises
  return .direct head v .raises

def absent (name : String) (ts : Tokens) : Option Tokens := do
  textMessage (← take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof",.word name,.comma,
    .str (word "undefined")] ts)

def caught (ts : Tokens) : Option Program := do
  let (src,t) ← evalCall (← take [.word "var",.word "err",.eq,.word "null",.semi,
    .word "try",.lc] ts)
  let t ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "err",.eq,.word "e",.semi,.rc] t
  let t ← textMessage (← take [.word "assert",.lp,.word "err",.word "instanceof",.word "SyntaxError"] t)
  let [] ← absent "anotherVariableNotReserveWord" (← absent "public" t) | none
  return .direct [] src .caught

def inherited (ts : Tokens) : Option Program := do
  let (head,t) ← leading (← Directive.declaration "testcase" ts)
  let (v,t) ← construct t
  let [] ← take [.rc,.word "testcase",.lp,.rp,.semi] t | none
  return .generated head v .normal

def globals (ts : Tokens) : Option Program := do
  let (built,v,t) ← match construct ts with
    | some (v,t) => pure (true,v,t)
    | none => do
      let (v,t) ← evalCall ts
      pure (false,v,t)
  let (a,t) ← Directive.checkedNumber "public" t
  let other := if built then "anotherVariable" else "anotherVariableNotReserveWord"
  let (b,[]) ← Directive.checkedNumber other t | none
  if built then return .generated [] v (.values a b)
  return .direct [] v (.values a b)

def parse (ts : Tokens) := thrown ts <|> caught ts <|> inherited ts <|> globals ts

def Observed : Program → Prop
  | .direct parent src test => ∃ i, Direct parent src test i
  | .generated parent v test => ∃ g i, Constructed parent v test g i

theorem approved_iff {p : Program} : approved p = true ↔ Observed p := by
  cases p with
  | direct parent src test =>
    rw [approved,Observed]
    constructor
    · cases parsed : readInner false src with
      | none => intro h;cases h
      | some i =>
        change (decide (test ≠ .normal) && _) = true → _
        rw [Bool.and_eq_true]
        exact fun yes => ⟨i,direct_ok parsed (of_decide_eq_true yes.1) yes.2⟩
    · rintro ⟨i,form,read,_,hit,_⟩
      rw [read]
      change (decide (test ≠ .normal) && _) = true
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true form,hit⟩
  | generated parent v test =>
    rw [approved,Observed]
    constructor
    · cases body : readFunction v with
      | none => intro h;cases h
      | some g =>
        dsimp only
        cases read : readInner true g.src with
        | none => intro h;cases h
        | some i => exact fun yes => ⟨g,i,built_ok body read yes⟩
    · rintro ⟨g,i,body,_,read,_,_,hit,_⟩
      rw [body];dsimp only;rw [read];exact hit

end JsProof.Test262.DirectiveEval
