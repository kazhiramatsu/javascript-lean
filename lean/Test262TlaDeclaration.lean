import Test262TlaOperand

/-!
Module declarations. A source identifier cannot name the synthetic
*default* binding. A factory is an ordinary strict, nullary function
whose complete body returns a fresh constructible ordinary function.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleAwait
open Values

namespace Read

-- Missing properties initialize from the default only when Get would
-- produce undefined. Restrict the key to one absent even on the prototype.
private def absent (x : String) : Bool :=
  !["constructor","hasOwnProperty","propertyIsEnumerable","isPrototypeOf",
    "valueOf","toString","toLocaleString","__proto__","__defineGetter__",
    "__defineSetter__","__lookupGetter__","__lookupSetter__"].contains x

def declaration (kind : Decl) (exported : Bool) (ts : Tokens) : Option (Code × Tokens) := do
  let (x,init,tail) ← if let some rest := eat "{" ts then do
    let (x,rest) ← name rest
    guard (absent x)
    let (value,rest) ← expr (← eat "=" rest)
    let rest ← take ["}","=","{","}"] rest
    pure (x,Init.missingProperty value,rest)
  else do
    let (x,rest) ← name ts
    if let some input := eat "=" rest then
      let (value,rest) ← expr input
      pure (x,Init.direct value,rest)
    else
      guard (kind != .immutable)
      pure (x,Init.absent,rest)
  let decl := Code.declare kind x init
  return (if exported then .seq decl (.publish x x) else decl,← eat ";" tail)

def factory (ts : Tokens) : Option (Code × Tokens) := do
  let (x,tail) ← name ts
  let tail ← take ["(",")","{","return","function","(",")","{","}",";","}"] tail
  return (.declare .factory x .absent,tail)

def derived (anonymous : Bool) (ts : Tokens) : Option (Code × Tokens) := do
  let (x,ts) ← if anonymous then some ("*default*",ts) else name ts
  let (f,ts) ← name (← eat "extends" ts)
  let (e,ts) ← expr (← eat "(" ts)
  let ts ← take [")","{","}"] ts
  let external := if anonymous then "default" else x
  return (.seq (.derive x f e) (.publish x external),ts)

def exported : Reader Code
  | .sym "class" :: ts => derived false ts
  | .sym "default" :: .sym "class" :: ts => derived true ts
  | .sym "default" :: ts => do
    let (value,ts) ← expr ts
    guard value.awaits
    return (.seq (.declare .immutable "*default*" (.direct value))
      (.publish "*default*" "default"),← eat ";" ts)
  | .sym "let" :: ts => declaration .mutable true ts
  | .sym "var" :: ts => declaration .variable true ts
  | .sym "const" :: ts => declaration .immutable true ts
  | _ => none

end Read

end JsProof.Test262.ModuleAwait
