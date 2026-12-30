import Test262LineBreaksSemantics

/-!
One complete grammar for empty Script bodies, adjacent string
expression statements with a line boundary, and literal assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LineBreaks
open JsProof.Values (Text Datum)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open LanguageWords (installed)
abbrev lex := WhiteLex.lex

def check (ts : Tokens) : Option (Check × Tokens) := do
  let t ← take [.word "assert",.dot] ts
  let (eq,t) ← match take [.word "sameValue"] t with
    | some t => some (true,t)
    | none => do pure (false,← take [.word "notSameValue"] t)
  let t ← take [.lp,.word "prop"] t
  if let some t := take [.comma] t then
    let (s,t) ← string t
    return (.text eq s,← textMessage t)
  guard eq
  if let some t := take [.dot,.word "length",.comma] t then
    let ⟨.number n,_,_⟩::t := t | none
    return (.length n,← textMessage t)
  let ⟨.number n,_,_⟩::t ← take [.lb] t | none
  let (s,t) ← string (← take [.rb,.comma] t)
  return (.index n s,← textMessage t)

def projection (ts : Tokens) : Option Program := do
  let (s,t) ← string (← take [.word "var",.word "prop",.eq] ts)
  let (a,t) ← check (← take [.semi] t)
  let (b,t) ← check t
  let (c,[]) ← check t | none
  return .projection s a b c

def numbers (ts : Tokens) : Option Program := do
  let ⟨.number a,_,_⟩::t ← take [.word "assert",.dot,.word "sameValue",.lp] ts | none
  let ⟨.number b,_,_⟩::t ← take [.comma] t | none
  let [] ← take [.rp,.semi] t | none
  return .numbers a b

def parse : Tokens → Option Program
  | [] => some .trivia
  | [⟨.str a,_,_⟩,⟨.str b,true,_⟩] => some (.separated a b)
  | t => numbers t <|> projection t

theorem asi (a b : Text) (line raw raw' : Bool) :
    parse [⟨.str a,line,raw⟩,⟨.str b,true,raw'⟩] = some (.separated a b) ∧
    Directive.endLiteral [⟨.str b,true,raw'⟩] = some [⟨.str b,true,raw'⟩] ∧
    Directive.endLiteral [⟨.str b,false,raw'⟩] = none ∧
    parse [⟨.str a,line,raw⟩,⟨.str b,false,raw'⟩] = none := by
  cases raw <;> exact ⟨rfl,rfl,rfl,rfl⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated strict ok⟩

theorem Pass.replay (ok : Pass strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    WhiteLex.Scanned false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,WhiteLex.scanned scan,parsed,run.1⟩

end JsProof.Test262.LineBreaks
