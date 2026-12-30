import Test262IntlTagSyntax

/-!
Script parsing requires full consumption and at least one tag observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTag
open Values Objects

namespace Read
open PromiseMethod (take message)
open IntlConstruction.Read (assertion instanceExpr)

def source (ts : Tokens) : Option (Holder × Receiver × Tokens) := do
  if let some t := take [.word "Intl",.dot,.word "toString",.lp,.rp] ts then
    return (.namespaceObject,.direct,t)
  let t ← take [.word "Object",.dot,.word "prototype",.dot,.word "toString",.dot,
    .word "call",.lp] ts
  if let some (s,r,t) := instanceExpr t then return (.prototype s,.fresh r,← take [.rp] t)
  let (x,t) ← holder t
  return (x,.original,← take [.rp] t)

def display (ts : Tokens) : Option (Holder × Action × Tokens) := do
  let (x,r,t) ← source (← take assertion ts)
  let ⟨.comma,_⟩::⟨.str label,_⟩::t := t | none
  return (x,.display r label,← message t)

def action (ts : Tokens) : Option (Holder × Action × Tokens) :=
  display ts <|> lookup ts <|> change ts <|> remove ts

def more (owner : Holder) : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,c,t) ← action ts
    guard (x = owner)
    return c::(← more owner n t)
end Read

def parse (ts : Tokens) : Option Program := do
  let (x,c,t) ← Read.action ts
  let actions := c::(← Read.more x 10 t)
  guard (actions.any fun a => match a with | .display .. => true | _ => false)
  return ⟨x,actions⟩
end JsProof.Test262.IntlTag
