import Test262DynamicArgumentDeclarations

/-!
Only helper definitions whose complete bodies have been consumed can supply a generator, tag function or constructor. A constructor's own conversion must be explicitly installed on the same binding. The reader enforces the return, yield and async lexical restrictions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicArgument.Read
open Values
open JsProof.Test262.Runtime (Lexeme Tokens)
open ModuleAsync.Read (take sameLine)

def generator (ts : Tokens) : Option (Intro × Tokens) := do
  let (g,t) ← ident true ts
  let t ← take [.lp,.rp,.lc,.word "return"] t
  guard (sameLine t)
  let t ← take [.word "import",.lp,.word "yield"] t
  let (sent,t) := match t with
    | ⟨.number n,false⟩ :: rest => (some n,rest)
    | _ => (none,t)
  return (.declare false g (.generator sent),← take [.rp,.semi,.rc] t)

def tag (f : String) (ts : Tokens) : Option (Intro × Tokens) := do
  let (arg,t) ← ident true ts
  let t ← take [.rp,.lc,.word "return"] t
  guard (sameLine t)
  return (.declare false f .tag,← take [.word arg,.lb,.number 0,.rb,.semi,.rc] t)

def constructor (strict : Bool) (f : String) (ts : Tokens) : Option (Intro × Tokens) := do
  let t ← take [.rp,.lc,.word "return"] ts
  guard (sameLine t)
  let t ← take [.word "import",.lp,.word "new",.dot,.word "target",.rp,.semi,.rc] t
  let t ← take [.word f,.dot,.word "toString",.eq] t
  let (body,t) ← ref strict (← arrow t)
  return (.declare false f (.constructor body),← take [.semi] t)

def helper (strict : Bool) : Reader Intro
  | ⟨.star,_⟩ :: t => generator t
  | ts => do
    let (f,t) ← ident true ts
    let t ← take [.lp] t
    tag f t <|> constructor strict f t

def introOne (strict : Bool) : Reader Intro
  | ⟨.word "const",_⟩ :: t => declaration strict false t
  | ⟨.word "let",_⟩ :: t => declaration strict true t
  | ⟨.word "function",_⟩ :: t => helper strict t
  | ts => do
    if let some frozen := freeze ts then return frozen
    let (spec,t) ← overrideOf strict ts
    return (.patch spec,t)

def prelude (strict : Bool) : Nat → Reader (List Intro)
  | _,ts@(⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: _) => some ([],ts)
  | 0,_ => none
  | n+1,ts => do
    let (first,t) ← introOne strict ts
    let (more,tail) ← prelude strict n t
    return (first :: more,tail)

end JsProof.Test262.DynamicArgument.Read
