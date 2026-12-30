import Test262IntlDisplayErrorsSyntax

/-!
A declaration followed by assignments keeps its original name
throughout. For fresh literals the option key and seeded type must
also agree at every call. The last assertion consumes the array case.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDisplayErrors
open Values Objects


namespace Read
open PromiseMethod (take)

def first (ts : Tokens) : Option (Bool × String × Bool × Argument × Tokens) := do
  if let some t := take [.word "var",.word "options",.eq,.lc] ts then
    let ⟨.word key,_⟩::⟨.colon,_⟩::t := t | none
    let (v,t) ← argument t
    return (true,key,false,v,← repeatCall (← take [.rc,.semi] t))
  let (key,seed,v,t) ← literal ts
  return (false,key,seed,v,t)

def next (reuse : Bool) (name : String) (seed : Bool) (ts : Tokens) :
    Option (Argument × Tokens) := do
  if reuse then
    let (v,t) ← argument (← take [.word "options",.dot,.word name,.eq] ts)
    return (v,← repeatCall (← take [.semi] t))
  let (other,used,v,t) ← literal ts
  guard (other = name ∧ seed = used)
  return (v,t)

def chain (reuse : Bool) (name : String) (seed : Bool) :
    Nat → Argument → Tokens → Option (List Objects.Value × List Text)
  | _,.array xs,[] => some ([],xs)
  | n+1,.primitive v,t => do
    let (arg,t) ← next reuse name seed t
    let (vs,xs) ← chain reuse name seed n arg t
    return (v::vs,xs)
  | _,_,_ => none
end Read

def parse (ts : Tokens) : Option Program := do
  let miss := Read.required ts
  let (reuse,name,seed,v,t) ← Read.first (miss.getD ts)
  if miss.isSome then guard (!reuse && !seed && decide (name = "type"))
  let (vs,xs) ← Read.chain reuse name seed t.length v t
  return ⟨miss.isSome,reuse,name,seed,vs,xs⟩

end JsProof.Test262.IntlDisplayErrors
