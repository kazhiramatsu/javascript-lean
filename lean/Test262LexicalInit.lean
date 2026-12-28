import Test262LexicalInitProgram
import Test262AsyncFromSyncSyntax

/-!
The only guarded operation is the complete source callback. Direct use requires a real block or IIFE inside that callback. Captured use instead requires the declaration after the assertion and preserves the return line-terminator restriction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalInit
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take tight)

def lex := AsyncFromSync.lexAll

def scope (ts : Tokens) : SiteKind × Tokens :=
  match take [.lc] ts with
  | some rest => (.block,rest)
  | none => match take [.lp,.word "function",.lp,.rp,.lc] ts with
    | some rest => (.procedure,rest)
    | none => (.script,ts)

def close : SiteKind → Tokens → Option Tokens
  | .block => take [.rc]
  | .procedure => take [.rc,.lp,.rp,.rp,.semi]
  | .script => some

def assertion := take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",
  .comma,.word "function",.lp,.rp,.lc]

def endAssertion := take [.rc,.rp,.semi]

def keyword (ts : Tokens) : Option (Bool × Tokens) := do
  if let some rest := take [.word "const",.word "x"] ts then pure (true,rest)
  else pure (false,← take [.word "let",.word "x"] ts)

def declaration (ts : Tokens) : Option (Bool × Tokens) := do
  let (fixed,ts) ← keyword ts
  let rest ← if fixed then take [.eq,.number 1,.semi] ts else take [.semi] ts
  pure (fixed,rest)

def direct (ts : Tokens) : Option Program := do
  let (site,ts) := scope ts
  guard (site ≠ .script)
  let (fixed,kind,ts) ← if let some rest := take [.word "x",.semi] ts then do
      let (fixed,rest) ← declaration rest
      pure (fixed,Use.prior,rest)
    else do
      let (fixed,rest) ← keyword ts
      let rest ← take [.eq,.word "x",.plus,.number 1,.semi] rest
      pure (fixed,Use.initializer,rest)
  let [] ← endAssertion (← close site ts) | none
  pure ⟨site,fixed,kind⟩

def functionBody (ts : Tokens) : Option (Body × Tokens) := do
  let ts ← take [.word "function",.word "f",.lp,.rp,.lc] ts
  if let some rest := take [.word "return"] ts then
    pure (.getter,← take [.word "x",.plus,.number 1,.semi,.rc] (← tight rest))
  else
    pure (.setter,← take [.word "x",.eq,.number 1,.semi,.rc] ts)

def capturedUse (ts : Tokens) : Option Program := do
  let (site,ts) := scope ts
  let (op,ts) ← functionBody ts
  let ts ← take [.word "f",.lp,.rp,.semi] (← assertion ts)
  let (fixed,ts) ← declaration (← endAssertion ts)
  let [] ← close site ts | none
  pure ⟨site,fixed,.closure op⟩

def parse (ts : Tokens) : Option Program :=
  match assertion ts with
  | some tail => direct tail
  | none => capturedUse ts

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

end JsProof.Test262.LexicalInit
