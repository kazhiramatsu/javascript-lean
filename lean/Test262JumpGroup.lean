import Test262JumpGroupRead

/-!
One var declaration establishes count and i. Each subsequent command explicitly resets count. Every admitted loop must be followed by a concrete assertion. Successful decoding consumes the entire token stream.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpGroup
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take numberToken textToken)

def assertion (name : String) (ts : Tokens) : Option (Assertion × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word name,.comma] ts
  let (expected,ts) ← numberToken ts
  let (msg,ts) ← textToken (← take [.comma] ts)
  pure (⟨expected,msg⟩,← take [.rp,.semi] ts)

def command (ts : Tokens) : Option (Command × Tokens) := do
  let setup := take [.word "i",.eq,.number 0,.semi] ts
  let (ls,ts) ← labels [] (setup.getD ts)
  let (kind,ts) ← if setup.isSome then whileLoop ls ts else forLoop ls ts
  let (c,ts) ← assertion "count" ts
  if let some (i,rest) := assertion "i" ts then
    pure (⟨ls,kind,c,some i⟩,rest)
  else pure (⟨ls,kind,c,none⟩,ts)

def reset := take [.word "count",.eq,.number 0,.semi]

def commands : Nat → Tokens → Option Program
  | 0,_ => none
  | n+1,ts => do
    let (job,rest) ← command ts
    if rest.isEmpty then pure [job]
    else pure (job :: (← commands n (← reset rest)))

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "count"] ts
  if let some rest := take [.eq,.number 0,.comma,.word "i",.semi] ts then
    commands 16 rest
  else
    let rest ← take [.comma,.word "i",.semi] ts
    commands 16 (← reset rest)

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

end JsProof.Test262.JumpGroup
