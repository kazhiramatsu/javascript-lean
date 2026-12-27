import Test262ScopeEvalSyntax

/-!
Read each surrounding assert.throws and exact call target. For generators,
the bare call is outside the assertion, with only the first next inside.
The body contains a let statement, then an unshadowed direct eval.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ScopeEval
open Values Objects

namespace Read
open Defaults.Read (take)
open ParameterScope.Read (name)

def throws := take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma]
def callback (ts : Tokens) := do
  take [.word "function",.lp,.rp,.lc] (← throws ts)
def callEnd := take [.semi,.rc,.rp,.semi]

def block (ts : Tokens) : Option ((String × Text) × Tokens) := do
  let (x,ts) ← name (← take [.word "let"] ts)
  let (code,ts) ← evaluation (← take [.semi] ts)
  return ((x,code),← take [.semi,.rc] ts)

def iteration (path : List Runtime.Lexeme) (ts : Tokens) : Option (String × Tokens) := do
  let (iter,ts) ← name (← take [.word "var"] ts)
  let ts ← callback (← take [.lp,.rp,.semi] (← take path (← take [.eq] ts)))
  let tail ← callEnd (← take [.word iter,.dot,.word "next",.lp,.rp] ts)
  return (iter,tail)

def assignedObject (id : String) (ts : Tokens) : Option (Conflict × Tokens) := do
  if let some rest := take [.word "get"] ts then
    let (key,ts) ← name rest
    let ((x,code),ts) ← block (← take [.lp,.rp,.lc] ts)
    let ts ← callback (← take [.rc,.semi] ts)
    let ts ← callEnd (← take [.word id,.dot,.word key] ts)
    return (⟨.getter id key,x,code⟩,ts)
  if let some rest := take [.word "set"] ts then
    let (key,ts) ← name rest
    let (p,ts) ← name (← take [.lp] ts)
    let ((x,code),ts) ← block (← take [.rp,.lc] ts)
    let ts ← callback (← take [.rc,.semi] ts)
    let ts ← callEnd (← take [.word id,.dot,.word key,.eq,.word "null"] ts)
    return (⟨.setter id key p,x,code⟩,ts)
  let (gen,ts) := Defaults.Read.star ts
  let (key,ts) ← name ts
  let ((x,code),ts) ← block (← take [.lp,.rp,.lc] ts)
  if gen then
    let (iter,ts) ← iteration [.word id,.dot,.word key] (← take [.rc,.semi] ts)
    return (⟨.genMethod id key iter,x,code⟩,ts)
  let ts ← throws (← take [.rc,.dot,.word key,.semi] ts)
  return (⟨.method id key,x,code⟩,← take [.word id,.rp,.semi] ts)

def assigned (ts : Tokens) : Option (Conflict × Tokens) := do
  let (f,ts) ← name (← take [.word "var"] ts)
  let ts ← take [.eq] ts
  if let some rest := take [.lc] ts then return ← assignedObject f rest
  if let some rest := take [.word "function",.star,.lp,.rp,.lc] ts then
    let ((x,code),ts) ← block rest
    let (iter,ts) ← iteration [.word f] (← take [.semi] ts)
    return (⟨.generator true f iter,x,code⟩,ts)
  let ⟨.arrow,false⟩ :: ts ← take [.lp,.rp] ts | none
  let ((x,code),ts) ← block (← take [.lc] ts)
  let ts ← throws (← take [.semi] ts)
  return (⟨.arrow f,x,code⟩,← take [.word f,.rp,.semi] ts)

def declared (ts : Tokens) : Option (Conflict × Tokens) := do
  let (gen,ts) := Defaults.Read.star (← take [.word "function"] ts)
  let (f,ts) ← name ts
  let ((x,code),ts) ← block (← take [.lp,.rp,.lc] ts)
  if gen then
    let (iter,ts) ← iteration [.word f] ts
    return (⟨.generator false f iter,x,code⟩,ts)
  let ts ← callEnd (← take [.word f,.lp,.rp] (← callback ts))
  return (⟨.declaration f,x,code⟩,ts)

def conflict (ts : Tokens) : Option Conflict := do
  if let some rest := callback ts then
    let ((x,code),ts) ← block rest
    let [] ← take [.rp,.semi] ts | none
    return ⟨.immediate,x,code⟩
  let (result,[]) ← assigned ts <|> declared ts | none
  return result

end Read
end JsProof.Test262.ScopeEval
