import Test262LexicalShadowBlocks
import Test262ClassicForLabelRead

/-!
Complete Script productions fix the names and declaration kinds in both scopes. All initialized values and assertion operands are read independently. A missing initializer is allowed only on let. The only loop performs one test-successful iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalShadow
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take tight textToken)
open ForOf.Lexical (Atom num)

def lex := ClassicForLabel.lex

def literal (ts : Tokens) : Option (Atom × Tokens) := do
  match textToken ts with
  | some (text,tail) => pure (.primitive (.text text),tail)
  | none =>
    match take [.word "undefined"] ts with
    | some rest => pure (.undef,rest)
    | none => do
      let (n,rest) ← ForOf.smallNumber ts
      pure (num n,rest)

def binding (fixed : Bool) (name : String) (ts : Tokens) : Option (Atom × Tokens) := do
  let ts ← take [.word (if fixed then "const" else "let"),.word name] ts
  match take [.eq] ts with
  | some rest => literal rest
  | none => do
    guard (!fixed)
    pure (.undef,ts)

def declaration (fixed : Bool) (name : String) (ts : Tokens) : Option (Atom × Tokens) := do
  let (value,ts) ← binding fixed name ts
  pure (value,← take [.semi] ts)

def assertion (name : String) (ts : Tokens) : Option (Atom × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word name,.comma] ts
  let (value,ts) ← literal ts
  pure (value,← take [.rp,.semi] ts)

def two (ts : Tokens) : Option (Two × Tokens) := do
  let (x,ts) ← assertion "x" ts
  let (y,ts) ← assertion "y" ts
  pure (⟨x,y⟩,ts)

def readLoop (fixed : Bool) (ts : Tokens) : Option Program := do
  let (x,ts) ← declaration fixed "x" ts
  let (y,ts) ← declaration fixed "y" ts
  let ts ← if fixed then take [.word "var",.word "i",.eq,.number 0,.semi] ts else some ts
  let (u,ts) ← binding fixed "x" (← take [.word "for",.lp] ts)
  let ts ← if fixed then some ts else take [.comma,.word "i",.eq,.number 0] ts
  let ts ← tight (← take [.semi,.word "i",.word "<",.number 1,.semi,.word "i"] ts)
  let (v,ts) ← declaration fixed "y" (← take [.increment,.rp,.lc] ts)
  let (before,ts) ← two ts
  let (after,[]) ← two (← take [.rc] ts) | none
  pure (.loop ⟨fixed,⟨x,u⟩,⟨y,v⟩,before,after⟩)

def condition (fixed : Bool) (name : String) (ts : Tokens) : Option (Atom × Atom) := do
  let ts ← take [.word "if",.lp,.word "true",.rp,.lc] ts
  let (second,ts) ← declaration fixed name ts
  let (want,ts) ← assertion name ts
  let [] ← take [.rc] ts | none
  pure (second,want)

def single (ts : Tokens) : Option Program := do
  let (x,ts) ← declaration true "z" ts
  let (first,ts) ← declaration true "z" (← take [.lc] ts)
  let (outer,ts) ← assertion "z" (← take [.rc] ts)
  let (second,inner) ← condition true "z" ts
  pure (.blocks ⟨true,⟨x,first⟩,second,⟨outer,inner⟩,none⟩)

def dual (ts : Tokens) : Option Program := do
  let (x,ts) ← declaration false "x" ts
  let (y,ts) ← declaration false "y" ts
  let (u,ts) ← declaration false "y" (← take [.lc] ts)
  let (v,ts) ← declaration false "x" ts
  let (first,ts) ← two (← take [.rc] ts)
  let (second,inner) ← condition false "y" ts
  pure (.blocks ⟨false,⟨y,u⟩,second,⟨first.second,inner⟩,some (⟨x,v⟩,first.first)⟩)

def parse (ts : Tokens) : Option Program :=
  if (take [.word "const"] ts).isSome then single ts <|> readLoop true ts
  else dual ts <|> readLoop false ts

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

end JsProof.Test262.LexicalShadow
