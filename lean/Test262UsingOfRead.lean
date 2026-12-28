import Test262UsingOfRun

/-!
The binding lookahead restriction on using of applies to a
ForDeclaration in a ForInOfStatement. Neither a declaration beginning
with await nor the initializer in a three-clause for has this token
pair as its excluded prefix. A line break is only checked at the
restricted positions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UsingOf
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight)
open GeneratorMeta (ascii)
open AsyncFromSync (start)

def number : Tokens → Option (Nat × Tokens)
  | ⟨.number n,_⟩ :: ts => some (n,ts)
  | _ => none

def capture (ts : Tokens) : Option Source := do
  let ts ← take [.word "var",.word "using",.comma,.word "of",.eq,.lb,.lb] ts
  let (a,ts) ← number ts
  let (b,ts) ← number (← take [.rb,.comma,.lb] ts)
  let (c,ts) ← number (← take [.rb,.comma,.lb] ts)
  let ts ← take [.rb,.rb,.comma,.word "result",.eq,.lb,.rb,.semi,
    .word "for",.lp,.word "using",.word "of",.word "of",.lb] ts
  let (left,ts) ← number ts
  let (middle,ts) ← number (← take [.comma] ts)
  let (last,ts) ← number (← take [.comma] ts)
  let ts ← take [.rb,.rp,.lc,.word "result",.dot,.word "push",.lp,.word "using",.rp,
    .semi,.rc,.word "assert",.dot,.word "sameValue",.lp,.word "result",.dot,
    .word "length",.comma] ts
  let (size,ts) ← number ts
  let ts ← take [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,.word "result",
    .lb,.number 0,.rb,.comma] ts
  let (expected,ts) ← number ts
  let [] ← take [.rp,.semi] ts | none
  guard (last < 3)
  pure ⟨a,b,c,left,middle,last,size,expected⟩

def asyncBody (ts : Tokens) : Option Body := do
  let ts ← take [.word "function",.word "f",.lp,.rp,.lc] (← start "async" ts)
  match ts with
  | ⟨.word "for",_⟩ :: ⟨.lp,_⟩ :: ts =>
    let ts ← start "using" (← start "await" ts)
    let [] ← take [.word "of",.word "of",.lb,.rb,.rp,.lc,.rc,.rc] ts | none
    pure .forOf
  | _ =>
    let ts ← start "using" (← start "await" ts)
    let [] ← take [.word "x",.eq,.word "null",.comma,.word "y",.eq,.word "null",.semi,.rc] ts
      | none
    pure .declarations

def lexical (ts : Tokens) : Option Bool := do
  let ts ← start "using" (← take [.lc] ts)
  let rest ← take [.word "x",.eq,.word "null"] ts
  match rest with
  | [⟨.semi,_⟩,⟨.rc,_⟩] => pure false
  | _ =>
    let [] ← take [.comma,.word "y",.eq,.word "null",.semi,.rc] rest | none
    pure true

def stopAt (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← start "using" (← take [.word "for",.lp] ts)
  take [.word name,.eq,.word "null",.semi,.semi,.rp,.word "break",.semi] ts

def parse (ts : Tokens) : Option Program := do
  match ts with
  | ⟨.word "async",_⟩ :: _ => pure (.dormant (← asyncBody ts))
  | ⟨.word "var",_⟩ :: _ => pure (.assign (← capture ts))
  | ⟨.lc,_⟩ :: _ => pure (.nulls (← lexical ts))
  | _ =>
    let [] ← stopAt "of" (← stopAt "x" ts) | none
    pure .immediateBreak

end JsProof.Test262.UsingOf
