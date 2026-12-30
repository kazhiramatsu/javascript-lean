import Test262IntlConstructionSyntax

/-!
Full Script reader for constructor identity, object prototypes, extensibility and direct calls. Only fixed fresh binding sites are used, and each later read must name the binding introduced by the declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlConstruction
open Values Objects

open Objects.Intl (Service Request)
namespace Read
open PromiseMethod (take message)

def fnParent (ts : Tokens) : Option Program := do
  let (s,t) ← service (← take parent ts)
  let [] ← message (← take [.rp,.comma,.word "Function",.dot,.word "prototype"] t) | none
  return ⟨s,.constructorParent⟩

def back (ts : Tokens) : Option Program := do
  let (s,t) ← service (← take assertion ts)
  let (expected,t) ← service (← take [.dot,.word "prototype",.dot,.word "constructor",.comma] t)
  let [] ← message t | none
  return ⟨s,.back expected⟩

def instanceParent (ts : Tokens) : Option Program := do
  let ⟨.word decl,_⟩::⟨.word name,_⟩::⟨.eq,_⟩::t := ts | none
  guard ((decl = "const" ∧ name = "value") ∨ (decl = "var" ∧ name = "obj"))
  let (s,r,t) ← instanceExpr t
  let (other,t) ← service (← take ([.semi] ++ parent ++ [.word name,.rp,.comma]) t)
  let [] ← message (← take [.dot,.word "prototype"] t) | none
  return ⟨s,.instanceParent r other⟩

def extensible (ts : Tokens) : Option Program := do
  let (s,r,t) ← instanceExpr (← take (assertion ++ [.word "Object",.dot,
    .word "isExtensible",.lp]) ts)
  let ⟨.word answer,_⟩::t ← take [.rp,.comma] t | none
  guard (answer = "true" ∨ answer = "false")
  let [] ← message t | none
  return ⟨s,.extensible r (answer == "true")⟩
end Read

def parse (ts : Tokens) : Option Program :=
  Read.withoutNew ts <|> Read.fnParent ts <|> Read.back ts <|>
    Read.instanceParent ts <|> Read.extensible ts
end JsProof.Test262.IntlConstruction
