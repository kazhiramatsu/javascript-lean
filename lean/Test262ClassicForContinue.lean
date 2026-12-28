import Test262ClassicForContinueLex

/-!
Read a sequence of independent probes-array assignments, each followed by one loop and its compareArray call. The callback must invoke the map element with an empty argument list. No closure is reused across resets.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForContinue
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Datum)
open AsyncFromSync (take tight textToken)

def literal : Tokens → Option (Datum × Tokens)
  | ⟨.str s,_⟩::ts => some (.text s,ts)
  | ⟨.number n,_⟩::ts => if n ≤ 1000 then some (.number (.ofNat n),ts) else none
  | _ => none

def values : Nat → Tokens → Option (List Datum × Tokens)
  | _,⟨.rb,_⟩::ts => some ([],ts)
  | 0,_ => none
  | n+1,ts => do
    let (v,ts) ← literal ts
    match ts with
    | ⟨.rb,_⟩::more => pure ([v],more)
    | ⟨.comma,_⟩::more => do
      let (rest,tail) ← values n more
      pure (v::rest,tail)
    | _ => none

def assertion (ts : Tokens) : Option (List Datum × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "compareArray",.lp,.word "probes",
    .dot,.word "map",.lp,.word "function",.lp,.word "f",.rp,.lc,.word "return"] ts
  let ts ← take [.word "f",.lp,.rp,.semi,.rc,.rp,.comma,.lb] (← tight ts)
  let (vs,ts) ← values 64 ts
  let ts ← match ts with
    | ⟨.comma,_⟩::⟨.str _,_⟩::tail => some tail
    | _ => some ts
  pure (vs,← take [.rp,.semi] ts)

def trial (ts : Tokens) : Option (Trial × Tokens) := do
  let ts ← take [.word "probes",.eq,.lb,.rb,.semi] ts
  let (mode,n,ts) ← ordinaryHead ts <|> labelled ts <|> bodyHead ts <|> pairHead ts
  let (expected,rest) ← assertion ts
  pure (⟨mode,n,expected⟩,rest)

def blocks : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_::_ => none
  | n+1,t::ts => do
    let (q,rest) ← trial (t::ts)
    pure (q :: (← blocks n rest))

def parse (ts : Tokens) : Option Program := do
  let q::qs ← blocks 8 (← take [.word "var"] ts) | none
  pure (q::qs)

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

end JsProof.Test262.ClassicForContinue
