import Test262LexicalForProgram
import Test262ClassicForLabelRead

/-!
Read both full classic for statements. Distinguish condition and increment commas, capture the lane being pushed, bind the consumer index in all positions and require exactly one assertion for each lane.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalFor
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take tight finish)
open ForOf (smallNumber)

def lex := ClassicForLabel.lex

def closure (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "function",.lp,.rp,.lc,.word "return"] ts
  let ts ← take [.word name] (← tight ts)
  take [.rc] (← finish ts)

def save (dest name : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word dest,.dot,.word "push",.lp] ts
  take [.rp] (← closure name ts)

def init (paired : Bool) (ts : Tokens) : Option (Option Nat × Option Phase × Tokens) := do
  if paired then
    let (base,ts) ← smallNumber (← take [.comma,.word "j",.eq] ts)
    pure (some base,some .body,← take [.semi] ts)
  else
    match take [.comma,.word "f",.eq] ts with
    | some rest => do
      let ts ← closure "i" rest
      pure (none,some .initializer,← take [.semi] ts)
    | none => pure (none,none,← take [.semi] ts)

def comma (here : Phase) (known : Option Phase) (ts : Tokens) : Option (Option Phase × Tokens) := do
  if known.isSome then pure (known,ts)
  else
    match save "a" "i" ts with
    | none => pure (none,ts)
    | some rest => pure (some here,← take [.comma] rest)

def statements (phase : Phase) (paired : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← match phase with
    | .guard | .update => some ts
    | .initializer => take [.word "a",.dot,.word "push",.lp,.word "f",.rp,.semi] ts
    | .body => do take [.semi] (← save "a" "i" ts)
  let ts ← if paired then do take [.semi] (← save "b" "j" ts) else some ts
  take [.rc] ts

def producer (ts : Tokens) : Option (Phase × Nat × Option Nat × Tokens) := do
  let ts ← take [.word "let",.word "a",.eq,.lb,.rb] ts
  let (paired,ts) := match take [.comma,.word "b",.eq,.lb,.rb] ts with
    | some rest => (true,rest)
    | none => (false,ts)
  let ts ← take [.semi,.word "for",.lp,.word "let",.word "i",.eq,.number 0] ts
  let (base,p,ts) ← init paired ts
  let (p,ts) ← comma .guard p ts
  let (n,ts) ← smallNumber (← take [.word "i",.word "<"] ts)
  guard (n ≤ 64)
  let (p,ts) ← comma .update p (← take [.semi] ts)
  let phase := p.getD .body
  let ts ← take [.increment,.word "i"] ts
  let ts ← if paired then take [.comma,.increment,.word "j"] ts else some ts
  let ts ← statements phase paired (← take [.rp,.lc] ts)
  pure (phase,n,base,ts)

def expectedTerm (counter : String) (ts : Tokens) : Option (Expect × Tokens) := do
  match take [.word counter] ts with
  | none => do
    let (n,ts) ← smallNumber ts
    pure (.literal n,ts)
  | some rest =>
    match take [.plus] rest with
    | none => pure (.index,rest)
    | some tail => do
      let (n,ts) ← smallNumber tail
      pure (.offset n,ts)

def assertion (counter lane : String) (ts : Tokens) : Option (Expect × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (e,ts) ← expectedTerm counter ts
  pure (e,← take [.comma,.word lane,.lb,.word counter,.rb,.lp,.rp,.rp,.semi] ts)

def parse (ts : Tokens) : Option Program := do
  let (phase,n,base,ts) ← producer ts
  let ts ← take [.word "for",.lp,.word "let"] ts
  let (counter,ts) ← match take [.word "k"] ts with
    | some rest => some ("k",rest)
    | none => do pure ("j",← take [.word "j"] ts)
  let ts ← take [.eq,.number 0,.semi,.word counter,.word "<",.number n,.semi,
    .increment,.word counter,.rp,.lc] ts
  let (first,ts) ← assertion counter "a" ts
  let (second,ts) ← match base with
    | none => some (none,ts)
    | some offset => do
      let (e,ts) ← assertion counter "b" ts
      pure (some (offset,e),ts)
  let [] ← take [.rc] ts | none
  pure ⟨phase,n,first,second⟩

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

end JsProof.Test262.LexicalFor
