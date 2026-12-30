import Test262SmShellRun

/-!
The iterator helpers are checks of result.value followed by result.done. An unbound target or invalid call shape is rejected even after valid observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmShell
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take finish numberToken textToken)
open SmDelegate (need delegate eqCheck endCheck terminal produced)

abbrev Read (α : Type) := Tokens → Option (α × Tokens)
abbrev lex := SmDelegate.lex

def counter (ts : Tokens) := do
  let ts ← need [.word "function",.star,.word "g",.lp,.word "n",.rp,.lc,
    .word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,
    .word "i",.word "#lt",.word "n",.semi,.word "i",.increment,.rp,.word "yield",.word "i",.semi,.rc] ts
  delegate ts

def inner (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← numberToken (← take [.word "var",.word "inner",.eq,.word "g",.lp] ts)
  pure (n,← endCheck ts)

def outer (name : String) :=
  take [.word "var",.word name,.eq,.word "delegate",.lp,.word "inner",.rp,.semi]

def argument : Read (Option Nat)
  | ⟨.word "undefined",_⟩::ts => some (none,ts)
  | ⟨.number n,_⟩::ts => some (some n,ts)
  | _ => none

def helper (lookup : String → Option Target) (ts : Tokens) : Option (Instruction × Tokens) := do
  let ⟨.word check,_⟩::⟨.lp,_⟩::⟨.word id,_⟩::⟨.comma,_⟩::ts := ts | none
  guard (check == "assertIteratorNext" || check == "assertIteratorDone")
  let who ← lookup id
  let (v,ts) ← argument ts
  let expected : SmDelegate.Shape := ⟨v,some (check == "assertIteratorDone")⟩
  pure (.check who ⟨expected,false⟩,← endCheck ts)

def sequence (one : Read Instruction) : Nat → Read Program
  | 0,_ => none
  | n+1,ts => do
    match one ts with
    | none => some ([],ts)
    | some (i,ts) =>
      let (items,ts) ← sequence one n ts
      pure (i::items,ts)

def lookupShared : String → Option Target
  | "inner" => some .inner
  | "outer1" => some .primary
  | "outer2" => some .sibling
  | _ => none

def shared (ts : Tokens) : Option Program := do
  let (n,ts) ← inner ts
  let ts ← outer "outer2" (← outer "outer1" ts)
  let (qs,[]) ← sequence (helper lookupShared) 65 ts | none
  guard (!qs.isEmpty)
  pure (.create (.range n) .base :: qs)

def replacement (ts : Tokens) : Option (Instruction × Tokens) := do
  let ts ← take [.word "innerNextFn",.eq] ts
  if let some ts := take [.word "GeneratorObjectPrototype_next",.semi] ts then
    pure (.replace .native,ts)
  else
    let ts ← need [.word "function",.lp,.rp,.lc,.word "return",.lc] ts
    let (fn,ts) ← if let some t := take [.word "patched",.colon,.word "true"] ts then
      some (Method.patched,t)
    else do
      let (v,ts) ← numberToken (← take [.word "value",.colon] ts)
      pure (Method.finish v,← take [.comma,.word "done",.colon,.word "true"] ts)
    pure (.replace fn,← take [.rc,.semi,.rc,.semi] ts)

def flag (ts : Tokens) : Option (Instruction × Tokens) := do
  let ts ← take [.word "true",.comma] (← eqCheck ts)
  let called := take [.word "GeneratorObjectPrototype_next",.dot,.word "call",.lp,.word "outer",.rp] ts
  let ts ← if called.isSome then called else take [.word "outer",.dot,.word "next",.lp,.rp] ts
  let ts ← take [.dot,.word "patched",.rp,.semi] ts
  pure (.check (if called.isSome then .viaOriginal else .primary) ⟨⟨none,none⟩,true⟩,ts)

def command (ts : Tokens) := helper (fun x => if x = "outer" then some .primary else none) ts
  <|> replacement ts <|> flag ts

def region (prototype : Bool) (ts : Tokens) : Option (Program × Tokens) := do
  let (n,ts) ← inner ts
  let ts ← outer "outer" ts
  let ts ← need [.word "var",.word "innerNextFn",.eq,.word "GeneratorObjectPrototype_next",.semi,
    .word (if prototype then "GeneratorObjectPrototype" else "inner"),.dot,.word "next",.eq,
    .word "function",.lp,.rp,.lc,.word "return",.word "innerNextFn",.dot,.word "call",.lp,
    .word "this",.rp,.semi,.rc,.semi] ts
  let (qs,ts) ← sequence command 65 ts
  guard (!qs.isEmpty)
  pure (.create (.range n) (if prototype then .inherited else .own) :: qs,ts)

def patch (ts : Tokens) : Option Program := do
  let ts ← need [.word "var",.word "GeneratorObjectPrototype",.eq,.word "Object",.dot,
    .word "getPrototypeOf",.lp,.word "g",.rp,.dot,.word "prototype",.semi,.word "var",
    .word "GeneratorObjectPrototype_next",.eq,.word "GeneratorObjectPrototype",.dot,.word "next",.semi] ts
  let (own,ts) ← region false ts
  let (prototype,[]) ← region true ts | none
  pure (own ++ prototype)

end JsProof.Test262.SmShell
