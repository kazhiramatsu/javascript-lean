import Test262ScopeEvalSyntax

/-!
The scanner keeps the parentheses around the comma expression and the
line terminator restrictions in the saved function expressions. Class
methods and lexical eval aliases are excluded.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ScopeEval
open Values Objects

namespace Read
open Defaults.Read (take)
open ParameterScope.Read (name capture)

def probes (ts : Tokens) : Option (List String × Tokens) := do
  let (a,ts) ← name (← take [.word "var"] ts)
  let (b,ts) ← name (← take [.comma] ts)
  if let some tail := take [.semi] ts then return ([a,b],tail)
  let (c,ts) ← name (← take [.comma] ts)
  return ([a,b,c],← take [.semi] ts)

def piece (ts : Tokens) : Option (Piece × Tokens) := do
  let (arg,ts) ← name ts
  let ts ← take [.eq] ts
  if let some paren := take [.lp] ts then
    let (text,ts) ← evaluation paren
    let (c,ts) ← capture (← take [.comma] ts)
    return (⟨arg,some text,c⟩,← take [.rp] ts)
  let (c,ts) ← capture ts
  return (⟨arg,none,c⟩,ts)

def body (ts : Tokens) : Option (Option Capture × Tokens) := do
  if let some rest := take [.rc] ts then return (none,rest)
  let (c,tail) ← capture ts
  return (some c,← take [.semi,.rc] tail)

def invoke (t : Target) (ts : Tokens) : Option Tokens := do
  let ts ← take [.lp,.rp] (← ParameterScope.Read.path t ts)
  if let .expression true := t then
    if let some rest := take [.rp,.dot,.word "next",.lp,.rp,.semi] ts then return rest
  let ts ← if t.deferred then take [.dot,.word "next",.lp,.rp] ts else some ts
  ParameterScope.Read.finish t ts

def activation (ts : Tokens) : Option Activation := do
  let ((x,value),ts) ← ParameterScope.Read.declaration ts
  let (names,ts) ← probes ts
  let (target,ts) ← ParameterScope.Read.target ts
  let (a,ts) ← piece (← take [.lp] ts)
  let (b,ts) ← piece (← take [.comma] ts)
  let (c,ts) ← body (← ParameterScope.Read.bodyStart target (← take [.rp] ts))
  let checks ← ParameterScope.Read.checks 3 (← invoke target ts)
  return ⟨x,value,names,target,a,b,c,checks⟩
end Read
end JsProof.Test262.ScopeEval
