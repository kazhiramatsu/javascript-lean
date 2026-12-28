import Test262BlockAbruptChain
import Test262ForInGuardLex

/-!
A complete optional ReferenceError check and one or more try/catch statements. Every unreachable statement has to parse. Throw arguments must be on the same logical line as the keyword.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockAbrupt
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight textToken)
open Values (Text)

def lex := ForInGuard.lex

def probe := take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,
  .word "function",.lp,.rp,.lc,.lc,.word "x",.lp,.rp,.semi,.rc,.rc,.rp,.semi]

def diagnostic (tail : List Lexeme) (ts : Tokens) : Option (Text × Tokens) := do
  let ts ← tight (← take [.word "throw"] ts)
  let (msg,ts) ← textToken (← take [.word "new",.word "Test262Error",.lp] ts)
  pure (msg,← take (tail ++ [.rp,.semi]) ts)

def readBody : Nat → Tokens → Option (Body × Tokens)
  | 0,_ => none
  | fuel+1,ts => do
    let (head,ts) ← match take [.lc] ts with
      | some more => do
        let (body,rest) ← readBody fuel more
        pure (Body.block body,← take [.rc] rest)
      | none => do
        let (x,rest) ← Completions.literal (← tight (← take [.word "throw"] ts))
        pure (Body.literal x,← take [.semi] rest)
    if (take [.rc] ts).isSome || (take [.word "throw",.word "new"] ts).isSome then
      pure (head,ts)
    else
      let (rest,ts) ← readBody fuel ts
      pure (.more head rest,ts)

def readTest (ts : Tokens) : Option (Test × Tokens) := do
  let (body,ts) ← readBody 16 (← take [.word "try",.lc] ts)
  let (poison,ts) ← diagnostic [] ts
  let ts ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,
    .word "if",.lp,.word "e",ForInGuard.ne] ts
  let (v,ts) ← Completions.literal ts
  let (msg,ts) ← diagnostic [.plus,.word "e"] (← take [.rp,.lc] ts)
  pure (⟨body,poison,v,msg⟩,← take [.rc,.rc] ts)

def readMore : Nat → Tokens → Option (List Test)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (test,ts) ← readTest ts
    pure (test :: (← readMore n ts))

def parse (ts : Tokens) : Option Program := do
  let (pre,ts) := match probe ts with
    | some more => (true,more)
    | none => (false,ts)
  let (first,ts) ← readTest ts
  pure ⟨pre,first,← readMore 8 ts⟩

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

end JsProof.Test262.BlockAbrupt
