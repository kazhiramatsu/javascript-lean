import Test262JumpLineSeries
import Test262ClassicForLabelRead
import Test262ScopeEvalInstantiation

/-!
Read the token's actual line flag. No assumption about the separator comes from the assertion message. Only a complete four-site Script of the same loop family is accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpLine
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight numberToken textToken)

def lex := ClassicForLabel.lex

def countedHead (label counter : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word label,.colon,.word "for",.lp,.word "var",.word counter,.eq,.number 1,
    .semi,.word counter,.word "<",.number 2,.semi,.word counter] ts
  take [.increment,.rp,.lc] (← tight ts)

def target (name : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let ⟨.word s,line⟩::ts := ts | none
  guard (s = name)
  pure (line,← take [.semi] ts)

theorem target_line {name ts line tail} (ok : target name ts = some (line,tail)) :
    ∃ more, ts = ⟨.word name,line⟩::more ∧ take [.semi] more = some tail := by
  unfold target at ok
  split at ok
  · obtain ⟨_,hit,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨_,ran,last⟩ := GeneratorMeta.unpack ok
    cases last
    cases ScopeEval.allowed hit
    exact ⟨_,rfl,ran⟩
  · cases ok

def readJob (again : Bool) (site : Site) (ts : Tokens) : Option (Job × Tokens) := do
  let ts ← countedHead site.outer "i" ts
  let ts ← if again then countedHead (site.inner again) "j" ts
    else take [.word (site.inner again),.colon,.word "do",.lc] ts
  let (newline,ts) ← target site.outer (← take [.word (if again then "continue" else "break")] ts)
  let ts ← take [.rc,.word "while",.lp,.number 0,.rp,.semi,.rc,
    .word "assert",.dot,.word "sameValue",.lp,.word (if again then "j" else "i"),.comma] ts
  let (want,ts) ← numberToken ts
  let (msg,ts) ← textToken (← take [.comma] ts)
  pure (⟨site,newline,want,msg⟩,← take [.rp,.semi] ts)

def parseAll (again : Bool) (ts : Tokens) : Option Program := do
  let (a,ts) ← readJob again .one ts
  let (b,ts) ← readJob again .two ts
  let (c,ts) ← readJob again .three ts
  let (d,[]) ← readJob again .four ts | none
  pure ⟨again,[a,b,c,d]⟩

def parse (ts : Tokens) := parseAll false ts <|> parseAll true ts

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

end JsProof.Test262.JumpLine
