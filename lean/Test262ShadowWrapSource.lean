import Test262ShadowWrapSeries

/-!
Each accepted inner declaration is fresh for the metadata observations.
The post-creation revoke case explicitly reads the prior global assignment.
Bounds reject an unconsumed tail even when the first assertions passed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowWrap
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ShadowBase (V num str)
open Objects.BoundProperties (info lengthKey nameKey)
open Objects.BoundMetadata (SetInfo setInfo lengthValue)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
open ShadowEval (decode quoted)

def evaluation (ts : Tokens) : Option (Tokens × Tokens) := do
  let (body,t) ← quoted (← take [.word "r",.dot,.word "evaluate",.lp] ts)
  return (← decode body,← take [.rp] t)

def after (ts : Tokens) : Option (List Claim) := do
  let (body,t) ← evaluation (← take [.word "const",.word "fn",.eq] ts)
  let body ← revocable (← take [.word "globalThis",.dot,.word "revocable",.eq] body)
  let [] ← take [.word "globalThis",.dot,.word "revocable",.dot,.word "proxy",.semi] body | none
  let (revoke,t) ← evaluation (← take [.semi] t)
  let [] ← take [.word "revocable",.dot,.word "revoke",.lp,.rp] revoke | none
  let t ← ShadowGate.arrow "TypeError" (← take [.semi] t)
  let [] ← take [.word "fn",.lp,.rp,.rp,.semi] t | none
  return [.after]

def exceptions : Nat → Tokens → Option (List Claim)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    let (body,t) ← evaluation (← ShadowGate.arrow "TypeError" ts)
    let row ← denial body
    return row::(← exceptions n (← message t))

def assignments : Nat → Tokens → Option (List Claim)
  | 0,_ => none
  | _+1,[] => some []
  | _+1,⟨.word "for",line⟩::u => series (⟨.word "for",line⟩::u)
  | n+1,ts => do
    let (body,t) ← evaluation (← take [.word "wrapped",.eq] ts)
    let edit ← readTarget body
    let (q,t) ← request (← take [.semi] t)
    return .check edit q :: (← assignments n t)

def rows (ts : Tokens) : Option (List Claim) := do
  if let some t := take [.word "let"] ts then
    let ⟨.word "wrapped",_⟩::_ ← some t | none
    return ← assignments 17 t
  if let some _ := take [.word "const"] ts then return ← after ts
  exceptions 17 ts

def parse (ts : Tokens) : Option Program := do
  let (tag,t) ← ShadowGate.init .evaluate ts
  let claims ← rows (← take ShadowGate.setupRealm t)
  return ⟨tag,claims⟩

end JsProof.Test262.ShadowWrap
