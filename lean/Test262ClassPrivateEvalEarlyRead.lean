import Test262ClassPrivateEvalInner

/-!
A marker followed by a private access is checked at the point of
the direct eval. The outer class may have a declaration. A class
declaration later inside a method does not add its private names to
the surrounding method. The driver is checked against the exact entry
point and assertion constructor.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateEval
open Values Objects

namespace Read

def hiddenField : Tokens → Option (String × Tokens)
  | ⟨.hidden name,_⟩::ts => do
    guard (name != "constructor")
    return (name,← terminate ts)
  | _ => none

def later (outer : String) (ts : Tokens) : Option ((String × String) × Tokens) := do
  let (child,rest) ← cls (← eat (.word "class") ts)
  guard (child != outer)
  let (label,rest) ← hiddenField (← take [.word "extends",.word outer,.lc] rest)
  return ((child,label),← eat .rc rest)

def classSite (marker outer : String) (ts : Tokens) : Option (Location × Code × Tokens) := do
  if let some rest := take [.word "constructor",.lp,.rp,.lc] ts then
    let (code,rest) ← probe marker rest
    return (.constructor,code,← eat .rc rest)
  let (name,rest) ← key ts
  if let some xs := eat .assign rest then
    let (code,tail) ← probe marker xs
    return (.field name,code,tail)
  let (code,tail) ← probe marker (← take [.lp,.rp,.lc] rest)
  let (nested,tail) := match later outer tail with
    | some (pair,rest) => (some pair,rest)
    | none => (none,tail)
  return (.method name nested,code,← eat .rc tail)

def cleanEnd (ts : Tokens) : Option Tokens := do
  let rest ← eat .rc ts
  return (eat .semi rest).getD rest

def host (marker : String) (ts : Tokens) : Option (Host × Option Code × Tokens) := do
  if let some rest := eat (.word "class") ts then
    let (name,rest) ← cls rest
    let rest ← eat .lc rest
    let (decl,rest) := match hiddenField rest with
      | some (x,tail) => (some x,tail)
      | none => (none,rest)
    if let some tail := cleanEnd rest then
      return (.classBody name decl .outside,none,tail)
    let (site,code,rest) ← classSite marker name rest
    guard (code.target == .receiver)
    return (.classBody name decl site,some code,← cleanEnd rest)
  if let some rest := eat (.word "var") ts then
    let (x,rest) ← param rest
    guard (x != marker)
    return (.variable x,none,← terminate (← take [.assign,.lc,.rc] rest))
  let (f,rest) ← param (← eat (.word "function") ts)
  guard (f != marker)
  let (code,rest) ← probe marker (← take [.lp,.rp,.lc] rest)
  guard (code.target == .receiver)
  return (.function f,some code,← cleanEnd rest)

def invokeProbe (marker : String) (h : Host) (site : Option Code) (ts : Tokens) :
    Option (Code × Tokens) := do
  match h with
  | .variable x =>
    let (code,rest) ← probe marker ts
    guard (code.target == .local x)
    return (code,rest)
  | .function f =>
    return (← site,← terminate (← take [.word f,.lp,.rp] ts))
  | .classBody name _ .outside =>
    let (code,rest) ← probe marker ts
    guard (code.target == .construct name)
    return (code,rest)
  | .classBody name _ whereAt =>
    let rest ← take [.word "new",.word name,.lp,.rp] ts
    let rest ← match whereAt with
      | .method f _ => take [.dot,.word f,.lp,.rp] rest
      | _ => some rest
    return (← site,← terminate rest)

def early (ts : Tokens) : Option Early := do
  let (marker,tail) ← param (← eat (.word "var") ts)
  let tail ← terminate (← take [.assign,.word "false"] tail)
  let (decl,site,rest) ← host marker tail
  let (code,rest) ← invokeProbe marker decl site (← throws "SyntaxError" rest)
  let rest ← compareStart (← throwEnd rest)
  let (.flag expected,[]) ← finishComparison (← eat (.word marker) rest) | none
  return ⟨marker,decl,code,expected⟩

end Read
end JsProof.Test262.Classes.PrivateEval
