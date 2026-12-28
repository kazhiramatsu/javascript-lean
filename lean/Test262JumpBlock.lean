import Test262JumpBlockRead

/-!
Decode both logical and bitwise operators without changing their grouping. The report requires agreement of all final counter values, beyond what a short-circuited guard observes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpBlock
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take textToken tight)
open ForInGuard (ne bitAnd)
open Values (Text)

def mismatch (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← number (← take [.lp,.word name,ne] ts)
  pure (n,← take [.rp] ts)

def operands (nested : Bool) (ts : Tokens) : Option (Numbers × Tokens) := do
  let (x,ts) ← mismatch "x" (← take [.word "if",.lp] ts)
  let (y,ts) ← mismatch "y" (← take [.both] ts)
  if nested then
    let (xx,ts) ← mismatch "xx" (← take [.both] ts)
    let (yy,ts) ← mismatch "yy" (← take [bitAnd] ts)
    pure (⟨x,y,xx,yy⟩,ts)
  else pure (⟨x,y,0,0⟩,ts)

def fragment (name : String) (ts : Tokens) : Option (Text × Tokens) := do
  let (text,ts) ← textToken ts
  pure (text,← take [.plus,.word name] ts)

def message (nested : Bool) (ts : Tokens) : Option (List Text × Tokens) := do
  let ts ← tight (← take [.rp,.lc,.word "throw"] ts)
  let (a,ts) ← fragment "x" (← take [.word "new",.word "Test262Error",.lp] ts)
  let (b,ts) ← fragment "y" (← take [.plus] ts)
  if nested then
    let (c,ts) ← fragment "xx" (← take [.plus] ts)
    let (d,ts) ← fragment "yy" (← take [.plus] ts)
    pure ([a,b,c,d],ts)
  else pure ([a,b],ts)

def parse (ts : Tokens) : Option Program := do
  let (form,ts) ← readBody ts
  let (expected,ts) ← operands form.nested ts
  let (parts,ts) ← message form.nested ts
  let [] ← take [.rp,.semi,.rc] ts | none
  pure ⟨form,expected,parts⟩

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

end JsProof.Test262.JumpBlock
