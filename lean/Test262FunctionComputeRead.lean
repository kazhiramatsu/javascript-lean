import Test262FunctionComputeRun

/-!
Immediate calls consume the full function, arguments and guard expressions. The surface reader supports non-negative inputs through 22. The general recursion proofs have no fixed input cap. Every admitted integer literal must be at least the function's stopping argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionCompute
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken numberToken)
open FunctionNew.Read (Reader L dot guardEnd rejectIf failure)
open FunctionAlias.Read (textCheck numberCheck)
open GeneratorMeta (ascii unpack)
open ForInGuard (ne)
open Recursive (Form)

abbrev lex := ForInGuard.lex

namespace Read

def kind (name : String) := textCheck [.word "typeof",.word name]

def ret (ts : Tokens) : Option Tokens := do tight (← take [.word "return"] ts)

def call (name : String) (args : L) : L := [.word name,.lp] ++ args ++ [.rp]
def arg (i : Nat) : L := [.word "arguments",.lb,.number i,.rb]
def factExpression (form : Form) :=
  call form.target [.word "arg",.minus,.number 1] ++ [.star,.word "arg",.semi]

def input (form : Form) (n expected : Nat) (ts : Tokens) : Option (Program × Tokens) := do
  guard (form.stopping ≤ n)
  guard (n ≤ 22)
  pure (.factorial form (n-form.stopping) expected,ts)

theorem input_iff {form n expected ts p rest} : input form n expected ts = some (p,rest) ↔
    form.stopping ≤ n ∧ n ≤ 22 ∧ p = .factorial form (n-form.stopping) expected ∧ rest = ts := by
  constructor
  · intro ok
    obtain ⟨_,start,ok⟩ := unpack ok
    obtain ⟨_,limit,e⟩ := unpack ok
    cases e
    exact ⟨ScopeEval.allowed start,ScopeEval.allowed limit,rfl,rfl⟩
  · rintro ⟨start,limit,rfl,rfl⟩
    exact GeneratorMeta.repack (Recursive.enabled start)
      (GeneratorMeta.repack (Recursive.enabled limit) rfl)

theorem recovers {form n expected ts p rest} (read : input form n expected ts = some (p,rest)) :
    form.stopping + (n-form.stopping) = n := Nat.add_sub_of_le (input_iff.mp read).1

def recursive : Reader Program := fun ts => do
  let (form,ts) ← if let some t := take [.word "function",.word "__func"] ts then
      pure (Form.declaration,t)
    else do
      let t ← take [.word "var",.word "__func",.eq,.word "function"] ts
      if let some u := take [.word "__exp__func"] t then pure (Form.named,u)
      else pure (Form.anonymous,t)
  let ts ← take [.lp,.word "arg",.rp,.lc,.word "if",.lp,.word "arg",.same,.number 1,.rp,.lc] ts
  let ts ← take [.word "arg",.semi,.rc,.word "else",.lc] (← ret ts)
  let ts ← take (factExpression form) (← ret ts)
  let (n,ts) ← numberToken (← take [.rc,.rc,.semi,.word "var",.word "fact_of_3",.eq,
    .word "__func",.lp] ts)
  let (e,ts) ← numberCheck [.word "fact_of_3"] (← take [.rp,.semi] ts)
  input form n e ts

def inlineRec : Reader Program := fun ts => do
  let ts ← rejectIf [.word "typeof",.word "f",ne,.str (ascii "undefined")]
    [.plus,.word "typeof",.word "f"] ts
  let ts ← take [.word "if",.lp,.word "function",.word "f",.lp,.word "arg",.rp,.lc,
    .word "if",.lp,.word "arg",.same,.number 0,.rp] ts
  let ts ← take [.number 1,.semi,.word "else"] (← ret ts)
  let ts ← take (factExpression .inline) (← ret ts)
  let (n,ts) ← numberToken (← take [.rc,.lp] ts)
  let (e,ts) ← numberToken (← take [.rp,ne] ts)
  input .inline n e (← take [.semi] (← guardEnd [] ts))

def identity (coerce : Bool) : Reader Program := fun ts => do
  let ts ← take [.word "var",.word "x",.eq,.lp,.word "function",.word "__func",.lp,
    .word "arg",.rp,.lc] ts
  let ts ← take [.word "arg"] (← ret ts)
  let ts ← if coerce then take (.plus :: arg 1) ts else pure ts
  let (n,ts) ← numberToken (← take [.rc,.rp,.lp] ts)
  if coerce then
    let (s,ts) ← textToken (← take [.comma] ts)
    let (want,ts) ← textCheck [.word "x"] (← take [.rp,.semi] ts)
    let (k,ts) ← kind "__func" ts
    pure (.coerce n s want k,ts)
  else
    let (want,ts) ← numberCheck [.word "x"] (← take [.rp,.semi] ts)
    let (k,ts) ← kind "__func" ts
    pure (.identity n want k,ts)

def join : Reader Program := fun ts => do
  let ts ← take [.word "var",.word "x",.eq,.lp,.word "function",.word "__func",.lp,.rp,.lc] ts
  let (s,ts) ← textToken (← take (arg 0 ++ [.plus]) (← ret ts))
  let (a,ts) ← textToken (← take ([.plus] ++ arg 1 ++ [.rc,.rp,.lp]) ts)
  let (b,ts) ← textToken (← take [.comma] ts)
  let (want,ts) ← textCheck [.word "x"] (← take [.rp,.semi] ts)
  let (k,ts) ← kind "__func" ts
  pure (.join a s b want k,ts)

end Read

end JsProof.Test262.FunctionCompute
