import Test262IntlTargetSyntax

/-!
Only initialized result references can be reused. A declaration inside the individual assignment is accepted once. The repeatedly overwritten variable must be a distinct, previously declared mutable binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Intl (Service)
namespace Read
open PromiseMethod (take)
open IntlConstruction.Read (service parent)

def one (mode : Origin) (name : String) (ts : Tokens) : Option (Service × Item × Tokens) := do
  let (value,t) ← assignment mode name ts
  let (s,t) ← service t
  let (arg,t) ← request (← take [.comma,.lb] t)
  let (expected,t) ← compared mode (← take ([.comma,.word mode.name,.rp,.semi] ++
      parent ++ [.word name,.rp,.comma]) t)
  return (s,⟨value,arg,expected⟩,t)

def rest (mode : Origin) (name : String) (s : Service) : Nat → Tokens → Option (List Item)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let .other _ := mode | none
    let (next,x,t) ← one mode name t
    guard (s = next)
    return x::(← rest mode name s n t)
end Read

def parse (ts : Tokens) : Option Program := do
  let (mode,name,t) ← Read.fresh ts <|> Read.localTarget ts
  let (s,x,t) ← Read.one mode name t
  return ⟨mode,s,x::(← Read.rest mode name s 8 t)⟩
end JsProof.Test262.IntlTarget
