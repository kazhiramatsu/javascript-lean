import Test262LexicalSwitchCells
import Test262LexicalInit
import Test262ForOfSyntax

/-!
Single boolean case or default and a lexical declaration of x. Const needs a literal initializer even when the selector cannot match. All clauses and tokens are accounted for.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalSwitch
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take finish)

def lex := AsyncFromSync.lexAll

def flag (ts : Tokens) : Option (Bool × Tokens) := do
  match take [.word "true"] ts with
  | some rest => pure (true,rest)
  | none => pure (false,← take [.word "false"] ts)

def selectLabel (ts : Tokens) : Option (Option Bool × Tokens) := do
  match take [.word "case"] ts with
  | some rest => do
    let (tag,rest) ← flag rest
    pure (some tag,← take [.colon] rest)
  | none => pure (none,← take [.word "default",.colon] ts)

def readDecl (ts : Tokens) : Option (Decl × Tokens) := do
  let (fixed,ts) ← LexicalInit.keyword ts
  let (literal,ts) ← match take [.eq] ts with
    | some rest => do
      let (n,rest) ← ForOf.smallNumber rest
      pure (some n,rest)
    | none => pure (none,ts)
  let d : Decl := ⟨fixed,literal⟩
  guard d.valid
  pure (d,← finish ts)

def parse (ts : Tokens) : Option Program := do
  let (input,ts) ← flag (← take [.word "switch",.lp] ts)
  let (label,ts) ← selectLabel (← take [.rp,.lc] ts)
  let (decl,ts) ← readDecl ts
  let [] ← take [.rc] ts | none
  pure ⟨input,label,decl⟩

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

end JsProof.Test262.LexicalSwitch
