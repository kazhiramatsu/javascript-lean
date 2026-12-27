import Test262ModuleBindingsSyntax

/-!
Read the complete try/catch, including the catch parameter and
the two evaluated push arguments. The typeof expression in the catch
must refer to the exact name just read. Preserve core declarations,
imports and throws as operations on the shared module environment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleBindings
open Values

open ModuleLive
namespace Read
open ModuleAsync.Read (take)
open ModuleLive.Parse (binding closeAssertion literal terminate)

def log (ts : Tokens) : Option (List Action × Tokens) := do
  let (x,t) ← binding (← take [.word "export",.word "const"] ts)
  let t ← take [.eq,.lb,.rb,.semi] t
  return ([.log x,.core (.publish x x)],t)

def capture (ts : Tokens) : Option (Action × Tokens) := do
  let (x,t) ← binding (← take [.word "try",.lc] ts)
  let (e,t) ← binding (← take [.semi,.rc,.word "catch",.lp] t)
  let (a,t) ← binding (← take [.rp,.lc] t)
  guard (e != x && e != a)
  let t ← take [.dot,.word "push",.lp,.word e,.dot,.word "name",.comma,.word "typeof",
    .word x,.rp,.semi,.rc] t
  return (.capture x e a,t)

def inspect (ts : Tokens) : Option (Action × Tokens) := do
  let (x,t) ← binding (← take [.word "typeof"] ts)
  return (.inspect x,← terminate t)

def index : Reader Index
  | ⟨.dot,_⟩ :: ⟨.word "length",_⟩ :: t => some (.length,t)
  | ⟨.lb,_⟩ :: ⟨.number n,_⟩ :: ⟨.rb,_⟩ :: t => do
    guard (n < 4294967295)
    return (.item n,t)
  | _ => none

def observation (ts : Tokens) : Option (Action × Tokens) := do
  let (x,t) ← binding (← take [.word "assert",.dot,.word "sameValue",.lp] ts)
  let (k,⟨.comma,_⟩ :: t) ← index t | none
  let (v,t) ← literal t
  return (.read x k v,← closeAssertion t)

def ordinary : Cmd → Bool
  | .declaration _ (.definition _ (.ordinary (.update ..)) _) => false
  | .declaration _ (.definition ..) | .declaration _ (.variable none)
  | .declaration _ (.variable (some (.literal _))) | .declaration _ (.lexical _ (.literal _))
  | .publish .. | .forward .. | .request .. | .throws .. | .observe .. | .empty => true
  | _ => false

def item (ts : Tokens) : Option (List Action × Tokens) := do
  if let some result := log ts then return result
  if let some (a,t) := capture ts <|> inspect ts <|> observation ts then return ([a],t)
  let (cmds,t) ← ModuleLive.Parse.item ts
  guard (cmds.all ordinary)
  return (cmds.map Action.core,t)

def actions : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | 0,_::_ => none
  | fuel+1,ts => do
    let (here,rest) ← item ts
    return here ++ (← actions fuel rest)

end Read

end JsProof.Test262.ModuleBindings
