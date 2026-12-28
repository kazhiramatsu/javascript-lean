import Test262JumpLetProgram
import Test262ClassicForLabelRead

/-!
Only the enclosing loop may own a supplied label. Named continue and postfix increment cannot cross a line terminator. Inner block delimiters, the counter assertion and its message all come from the Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpLet
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take numberToken textToken tight)

def lex := ClassicForLabel.lex

def head (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← take [.word "for",.lp,.word "let",.word name,.eq,.number 0,.semi,
    .word name,.word "<"] ts
  let (n,ts) ← numberToken ts
  pure (n,← take [.semi,.rp,.lc] ts)

def bump (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word name] ts
  take [.increment,.semi] (← tight ts)

def named (label : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "continue"] ts
  take [.word label,.semi] (← tight ts)

def innerBody (ts : Tokens) : Option (Body × Tokens) := do
  let (2,ts) ← head "y" ts | none
  let ts ← bump "count" (← bump "y" ts)
  if let some rest := take [.word "continue",.semi,.rc] ts then
    pure (.two .within,rest)
  else if let some rest := take [.rc,.word "continue",.semi] ts then
    pure (.two .after,rest)
  else
    let rest ← take [.word "if",.lp,.word "y",.word "==",.number 2,.rp] ts
    pure (.two .outward,← take [.rc] (← named "outer" rest))

def loopBody (ts : Tokens) : Option (Body × Tokens) := do
  if let some rest := take [.word "while",.lp,.word "true",.rp,.lc] ts then
    let rest ← bump "count" (← bump "x" rest)
    pure (.one .viaWhile,← take [.rc] (← named "label" rest))
  else
    let ts ← bump "x" ts
    if let some rest := bump "count" ts then
      if let some endOfBody := take [.word "continue",.semi] rest then
        pure (.one .plain,endOfBody)
      else if let some endOfBody := named "label" rest then
        pure (.one .named,endOfBody)
      else
        let (text,rest) ← textToken (← take [.lc,.word "let",.word "x",.eq] rest)
        pure (.one (.innerBlock text),← take [.semi,.word "continue",.semi,.rc] rest)
    else innerBody ts

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "count",.eq,.number 0,.semi] ts
  let (ls,ts) := match ts with
    | ⟨.word label,_⟩ :: ⟨.colon,_⟩ :: rest => ([label],rest)
    | _ => ([],ts)
  let (limit,ts) ← head "x" ts
  let (body,ts) ← loopBody ts
  guard (ls = body.labels)
  let (want,ts) ← numberToken (← take [.rc,.word "assert",.dot,.word "sameValue",.lp,
    .word "count",.comma] ts)
  let (message,ts) ← textToken (← take [.comma] ts)
  let [] ← take [.rp,.semi] ts | none
  pure ⟨limit,body,want,message⟩

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,lexed,parsed,result⟩ := ok
  exact ⟨ts,p,lexed,parsed,check_iff.mpr result⟩

end JsProof.Test262.JumpLet
