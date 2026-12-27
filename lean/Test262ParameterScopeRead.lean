import Test262ParameterScopeSyntax

/-!
Source-bound definitions. The line bits on return operands and arrows are
part of the input. A block comment can carry a forbidden line terminator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ParameterScope
open Values Objects

namespace Read
open Defaults.Read (take star)

def name : Reader String
  | ⟨.word x,_⟩::ts => if Realm.scriptIdentifier x then some (x,ts) else none
  | _ => none

def literal : Reader Datum
  | ⟨.word "undefined",_⟩::ts => some (.undef,ts)
  | ⟨.word "null",_⟩::ts => some (.null,ts)
  | ⟨.word "true",_⟩::ts => some (.flag true,ts)
  | ⟨.word "false",_⟩::ts => some (.flag false,ts)
  | ⟨.word "NaN",_⟩::ts => some (.number .nan,ts)
  | ⟨.number n,_⟩::ts => some (.number (.ofNat n),ts)
  | ⟨.minus,_⟩::⟨.number n,_⟩::ts => some (.number (Number.ofNat n).negate,ts)
  | ⟨.str s,_⟩::ts => some (.text s,ts)
  | _ => none

def assignment (ts : Tokens) : Option ((String × Datum) × Tokens) := do
  let (id,ts) ← name ts
  let (v,ts) ← literal (← take [.eq] ts)
  return ((id,v),← take [.semi] ts)

def declaration (ts : Tokens) : Option ((String × Datum) × Tokens) := do
  assignment (← take [.word "var"] ts)

def probes (ts : Tokens) : Option (List String × Tokens) := do
  let (a,ts) ← name (← take [.word "var"] ts)
  if let some tail := take [.semi] ts then return ([a],tail)
  let (b,ts) ← name (← take [.comma] ts)
  return ([a,b],← take [.semi] ts)

def capture (ts : Tokens) : Option (Capture × Tokens) := do
  let (dst,ts) ← name ts
  let ⟨.word x,false⟩::rest ← take
    [.eq,.word "function",.lp,.rp,.lc,.word "return"] ts | none
  guard (Realm.scriptIdentifier x)
  return (⟨dst,x⟩,← take [.semi,.rc] rest)

def initial (ts : Tokens) : Option (Initial × Tokens) := do
  if let some (v,tail) := literal ts then return (.literal v,tail)
  let (c,tail) ← capture ts
  return (.probe c,tail)

def member (ts : Tokens) : Option (Member × Tokens) := do
  if let some tail := take [.word "set"] ts then
    let (x,tail) ← name tail
    return (.setter x,tail)
  let (gen,ts) := star ts
  let (x,tail) ← name ts
  return (.method x gen,tail)

def classMethod (x : String) (assigned : Bool) (ts : Tokens) : Option (Target × Tokens) := do
  let ts ← take [.lc] ts
  let mark := take [.word "static"] ts
  let (m,tail) ← member (mark.getD ts)
  guard (!mark.isSome || m.name != "prototype")
  return (.classMember x assigned mark.isSome m,tail)

def target : Reader Target
  | ⟨.lp,_⟩::⟨.word "function",_⟩::ts =>
    let (gen,ts) := star ts
    some (.expression gen,ts)
  | ⟨.lp,_⟩::⟨.lc,_⟩::ts => do
    let (m,tail) ← member ts
    return (.object m,tail)
  | ⟨.lp,_⟩::ts => some (.arrow,ts)
  | ⟨.word "function",_⟩::ts => do
    let (gen,ts) := star ts
    let (x,tail) ← name ts
    return (.declared x gen,tail)
  | ⟨.word "class",_⟩::ts => do
    let (x,ts) ← name ts
    classMethod x false ts
  | ⟨.word "var",_⟩::ts => do
    let (x,ts) ← name ts
    classMethod x true (← take [.eq,.word "class"] ts)
  | _ => none

def bodyStart : Target → Tokens → Option Tokens
  | .arrow, ⟨.arrow,false⟩::ts => take [.lc] ts
  | .arrow,_ => none
  | _,ts => take [.lc] ts

end Read
end JsProof.Test262.ParameterScope
