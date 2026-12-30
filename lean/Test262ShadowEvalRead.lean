import Test262ShadowEvalRun

/-!
Read the header and every claim. The other realm is available only
after the explicit singleton createRealm and Reflect.construct prefix.
A second bogus declaration or unconsumed argument is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowEval
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ShadowBase (V num str fresh initial realm validate)
open ErrorIdentity (Target Kind)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)

def outer : Tokens → Option (Bool × Tokens)
  | ⟨.word "var",_⟩::ts => do
    let t ← take [.word "other",.eq,.word "$262",.dot,.word "createRealm",.lp,.rp,.dot,
      .word "global",.semi,.word "var",.word "OtherTypeError",.eq,.word "other",.dot,
      .word "TypeError",.semi,.word "var",.word "OtherSyntaxError",.eq,.word "other",
      .dot,.word "SyntaxError",.semi,.word "var",.word "OtherShadowRealm",.eq,
      .word "other",.dot,.word "ShadowRealm",.semi,.word "var",.word "realm",.eq,
      .word "Reflect",.dot,.word "construct",.lp,.word "OtherShadowRealm",.comma,.lb,.rb,
      .rp,.semi] ts
    return (true,t)
  | ts => do return (false,← take ShadowGate.setupRealm ts)

def expected (foreign : Bool) : Tokens → Option (Expected × Tokens)
  | ⟨.word "TypeError",_⟩::t => some (.error false .typeError,t)
  | ⟨.word "SyntaxError",_⟩::t => some (.error false .syntax,t)
  | ⟨.word "OtherTypeError",_⟩::t => if foreign then some (.error true .typeError,t) else none
  | ⟨.word "OtherSyntaxError",_⟩::t => if foreign then some (.error true .syntax,t) else none
  | _ => none

def invocation (foreign : Bool) (ts : Tokens) : Option (Input × Tokens) := do
  let t ← take [.word (if foreign then "realm" else "r"),.dot,.word "evaluate",.lp] ts
  match t with
  | ⟨.number 1,_⟩::⟨.rp,_⟩::u => return (.number,u)
  | _ =>
    let (s,t) ← quoted t
    return (.script s,← take [.rp] t)

def throws (foreign : Bool) (ts : Tokens) : Option (Claim × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp] ts
  let (e,t) ← expected foreign t
  let ⟨.arrow,false⟩::t ← take [.comma,.lp,.rp] t | none
  let (x,t) ← invocation foreign t
  return (⟨x,e⟩,← message t)

def bogus (foreign : Bool) (ts : Tokens) : Option Claim := do
  guard foreign
  let t ← take [.word "const",.word "bogus",.eq,.lc,.rc,.semi,.word "assert",.dot,
    .word "throws",.lp] ts
  let (e,t) ← expected foreign t
  let t ← take [.comma,.word "function",.lp,.rp,.lc,.word "realm",.dot,.word "evaluate",
    .dot,.word "call",.lp,.word "bogus",.comma] t
  let (s,t) ← quoted t
  let [] ← message (← take [.rp,.semi,.rc] t) | none
  return ⟨.foreignReceiver s,e⟩

def same (foreign : Bool) (ts : Tokens) : Option (Claim × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (x,t) ← invocation foreign t
  let (v,t) ← literal (← take [.comma] t)
  let t ← take [.rp,.semi] t <|> message t
  return (⟨x,.same v⟩,t)

def isNaN (foreign : Bool) (ts : Tokens) : Option (Claim × Tokens) := do
  let t ← take [.word "assert",.lp,.word "Number",.dot,.word "isNaN",.lp] ts
  let (x,t) ← invocation foreign t
  return (⟨x,.nan⟩,← take [.rp,.rp,.semi] t)

def statements (foreign : Bool) : Nat → Tokens → Option (List Claim)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    if let some endCase := bogus foreign ts then return [endCase]
    let (row,t) ← throws foreign ts <|> same foreign ts <|> isNaN foreign ts
    return row :: (← statements foreign n t)

def parse (ts : Tokens) : Option Program := do
  let (s,t) ← ShadowGate.init .evaluate ts
  let (f,t) ← outer t
  let claims ← statements f 24 t
  return ⟨f,s,claims⟩

end JsProof.Test262.ShadowEval
