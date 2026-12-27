import Test262YieldDelegateRead

/-!
Restricted Script grammar, including the complete driver and the generator declaration. The restricted line boundary between yield and star is checked before reading the right operand. All loops here are parser bounds only.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldDelegate
open Values Objects

namespace Read

def source : Reader Source
  | ⟨.lb,_⟩ :: ts => do
    let (xs,ts) ← separated primitive .rb 17 ts
    return (.sequence xs,ts)
  | ⟨.str s,_⟩ :: ts => some (.text s,ts)
  | ts => do
    let (x,ts) ← name ts
    return (.name x,ts)

def protectedBody (g : Generator) (ts : Tokens) : Option (Generator × Tokens) := do
  let (recovery,ts) ← if let some tail := eat [.word "catch",.lp] ts then do
    let (x,tail) ← name tail
    let (es,tail) ← effects 17 (← eat [.rp,.lc] tail)
    pure (some (x,es),← eat [.rc] tail)
  else pure (none,ts)
  if let some tail := eat [.word "finally",.lc] ts then
    let (es,tail) ← effects 17 tail
    return ({g with recovery, cleanup := es},← eat [.rc,.rc] tail)
  guard recovery.isSome
  return ({g with recovery},← eat [.rc] ts)

def generator (ts : Tokens) : Option (Generator × Tokens) := do
  let (g,ts) ← name (← eat [.word "function",.star] ts)
  let ts ← eat [.lp,.rp,.lc] ts
  let (handler,ts) := match eat [.word "try",.lc] ts with
    | some tail => (true,tail)
    | none => (false,ts)
  let (destination,ts) ← if let some (x,ts) := name ts then do
    pure (some x,← eat [.eq] ts)
  else pure (none,ts)
  let ts ← eat [.word "yield"] ts
  guard (sameLine ts)
  let (src,ts) ← source (← eat [.star] ts)
  let (normal,ts) ← effects 17 (← eat [.semi] ts)
  let definition : Generator := {name := g, source := src, destination, normal}
  let ts ← eat [.rc] ts
  if handler then protectedBody definition ts else pure (definition,ts)

def request (ts : Tokens) : Option (Next × Tokens) := do
  let (i,ts) ← name ts
  let (m,ts) ← method (← eat [.dot] ts)
  let ts ← eat [.lp] ts
  if let some rest := eat [.rp] ts then return (⟨i,m,.value .undef⟩,rest)
  let (a,ts) ← atom ts
  return (⟨i,m,a⟩,← eat [.rp] ts)

def initial (ts : Tokens) : Option (Initial × Tokens) := do
  if let some tail := eat [.word "new",.word "Test262Error",.lp,.rp] ts then
    return (.testError,tail)
  if let some tail := eat define ts then
    let (ms,tail) ← literal tail
    let ((key,b),tail) ← getter tail
    return (.install ms key b,tail)
  if let some (ms,tail) := literal ts then return (.literal ms,tail)
  if let some tail := eat [.lb] ts then
    let (xs,tail) ← separated fields .rb 17 tail
    return (.collection xs,tail)
  if let some (call,tail) := request ts then return (.request call,tail)
  if let some (x,tail) := name ts then
    if let some tail := eat [.lp,.rp] tail then return (.start x,tail)
  let (v,ts) ← atom ts
  return (.atom v,ts)

def term (ts : Tokens) : Option (Term × Tokens) := do
  if let some tail := eat [.word "typeof"] ts then
    let (x,tail) ← name tail
    return (.kind x,tail)
  if let some tail := eat [.word "TypeError"] ts then return (.typeError,tail)
  if let some tail := eat [.word "ReferenceError"] ts then return (.referenceError,tail)
  if let some (x,tail) := name ts then
    if let some rest := eat [.dot,.word "constructor"] tail then return (.constructorOf x,rest)
    if let some rest := eat [.dot,.word "length"] tail then return (.length x,rest)
    if let some rest := eat [.dot] tail then
      let (k,rest) ← field rest
      guard (k == .done || k == .value)
      return (.field x k,rest)
    if let ⟨.lb,_⟩ :: ⟨.number n,_⟩ :: ⟨.rb,_⟩ :: rest := tail then
      guard (n < 16)
      return (.atIndex x n,rest)
  let (a,ts) ← atom ts
  return (.atom a,ts)

def assertion (ts : Tokens) : Option (Command × Tokens) := do
  if let some tail := eat [.word "throws",.lp,.word "TypeError",.comma,
      .word "function",.lp,.rp,.lc] ts then
    let (req,tail) ← request tail
    return (.throws req,← eat [.semi,.rc,.rp,.semi] tail)
  let (l,ts) ← term (← eat [.word "sameValue",.lp] ts)
  let (r,ts) ← term (← eat [.comma] ts)
  let ts := match ts with
    | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: rest => rest
    | more => more
  return (.same l r,← eat [.rp,.semi] ts)

def names : Nat → Reader (List String)
  | 0,_ => none
  | n+1,ts => do
    if let some rest := eat [.semi] ts then return ([],rest)
    let (x,ts) ← name (← eat [.comma] ts)
    let (xs,ts) ← names n ts
    return (x :: xs,ts)

def command (ts : Tokens) : Option (Command × Tokens) := do
  if let some (g,tail) := generator ts then return (.define g,tail)
  if let some tail := eat [.word "assert",.dot] ts then return ← assertion tail
  if let some tail := eat define ts then
    let (x,tail) ← name tail
    let ((key,body),tail) ← getter tail
    return (.getter x key body,← eat [.semi] tail)
  if let some (req,tail) := request ts then return (.request req,← eat [.semi] tail)
  let (decl,ts) := match eat [.word "var"] ts with
    | some tail => (true,tail)
    | none => (false,ts)
  let (x,ts) ← name ts
  if let some tail := eat [.eq] ts then
    let (init,tail) ← initial tail
    return (.set decl x init,← eat [.semi] tail)
  if decl then
    let (xs,tail) ← names 16 ts
    return (.reserve (x :: xs),tail)
  if let some tail := eat ([.lb] ++ symbol ++ [.rb,.eq]) ts then
    let (ctor,tail) ← factory tail
    return (.factory x ctor,← eat [.semi] tail)
  let (.flag b,ts) ← primitive (← eat [.dot,.word "done",.eq] ts) | none
  return (.update x b,← eat [.semi] ts)

def commands : Nat → Tokens → Option (List Command)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    let (c,ts) ← command ts
    let rest ← commands n ts
    return (c :: rest)

end Read

def parse (ts : Tokens) : Option Program := do
  return ⟨← Read.commands 65 ts⟩
end JsProof.Test262.YieldDelegate
