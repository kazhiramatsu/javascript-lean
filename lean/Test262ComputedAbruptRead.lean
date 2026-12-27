import Test262ComputedAbruptSyntax

/-!
A full-token reader. The only ASI production in this grammar is a field
terminated by the closing class brace. Throw and return reject a line break
before their operands. All callbacks, variable initializers and messages are
read even when a computed key prevents their subsequent execution.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.KeyAbrupt
open Values Objects

namespace Read
abbrev Tag := WithComputed.Kind

def eat (kind : Tag) : Tokens → Option Tokens
  | t::rest => if kind = t.kind then some rest else none
  | [] => none

def take : List Tag → Tokens → Option Tokens
  | [],ts => some ts
  | tag::tags,ts => do take tags (← eat tag ts)

def lower : Tokens → Option (String × Tokens)
  | ⟨.word x,_⟩::rest => if lowerName x then some (x,rest) else none
  | _ => none

def upper : Tokens → Option (String × Tokens)
  | ⟨.word x,_⟩::rest => if className x then some (x,rest) else none
  | _ => none

def term (ts : Tokens) : Option (Term × Tokens) := do
  let (x,rest) ← lower ts
  if let some tail := take [.lp,.rp] rest then return (⟨x,true⟩,tail)
  return (⟨x,false⟩,rest)

def returning : Tokens → Option (Body × Tokens)
  | ⟨.natural n,_⟩::rest => some (.returningNumber n,rest)
  | ⟨.lc,_⟩::⟨.rc,_⟩::rest => some (.returningObject,rest)
  | _ => none

def functionBody (ts : Tokens) : Option (Body × Tokens) := do
  let ⟨.word op,_⟩::⟨k,false⟩::tail ← take [.lp,.rp,.lc] ts | none
  let rest := ⟨k,false⟩::tail
  if op == "throw" then
    return (.raising,← take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc] rest)
  guard (op == "return")
  let (v,rest) ← returning rest
  return (v,← take [.semi,.rc] rest)

def member : Tokens → Option (Member × Tokens)
  | ⟨.word "undefined",_⟩::rest => some (.undef,rest)
  | ⟨.word "null",_⟩::rest => some (.null,rest)
  | ⟨.natural n,_⟩::rest => some (.number n,rest)
  | ⟨.lc,_⟩::⟨.rc,_⟩::rest => some (.object,rest)
  | ⟨.word "function",_⟩::rest => do
    let (v,tail) ← functionBody rest
    return (.function v,tail)
  | _ => none

def method : Tokens → Option (Method × Tokens)
  | ⟨.word "toString",_⟩::rest => some (.toString,rest)
  | ⟨.word "valueOf",_⟩::rest => some (.valueOf,rest)
  | ⟨.lb,_⟩::rest => do
    return (.exotic,← take [.word "Symbol",.dot,.word "toPrimitive",.rb] rest)
  | _ => none

def properties : Nat → Tokens → Option (List (Method × Member) × Tokens)
  | _,⟨.rc,_⟩::tail => some ([],tail)
  | 0,_ => none
  | n+1,ts => do
    let (k,rest) ← method ts
    let (v,rest) ← member (← eat .colon rest)
    if let some tail := eat .rc rest then return ([(k,v)],tail)
    let (more,tail) ← properties n (← eat .comma rest)
    return ((k,v)::more,tail)

def binding (ts : Tokens) : Option (Binding × Tokens) := do
  if let some rest := eat (.word "function") ts then
    let (name,rest) ← lower rest
    let (body,tail) ← functionBody rest
    return (.variable name body,tail)
  let (x,rest) ← lower (← eat (.word "var") ts)
  let rest ← eat .assign rest
  if let some tail := eat (.word "function") rest then
    let (body,tail) ← functionBody tail
    return (.variable x body,← eat .semi tail)
  if let some tail := take [.word "Object",.dot,.word "create",.lp,.word "null",.rp,.semi] rest then
    return (.object x true [],tail)
  let (items,tail) ← properties 4 (← eat .lc rest)
  return (.object x false items,← eat .semi tail)

def owner (ts : Tokens) : Option (Owner × Tokens) := do
  if let some rest := take [.lp,.lc] ts then return (.object,rest)
  if let some rest := take [.natural 0,.comma,.word "class",.lc] ts then return (.anonymous,rest)
  if let some rest := eat (.word "class") ts then
    let (x,rest) ← upper rest
    return (.declaration x,← eat .lc rest)
  let (x,rest) ← upper (← eat (.word "var") ts)
  return (.assigned x,← take [.assign,.word "class",.lc] rest)

def close : Owner → Tokens → Option Tokens
  | .object => take [.rc,.rp,.semi]
  | .anonymous | .assigned _ => take [.rc,.semi]
  | .declaration _ => eat .rc

def setterName : Tokens → Option (String × Tokens)
  | ⟨.word x,_⟩::rest => if identifier x then some (x,rest) else none
  | _ => none

def field (ts : Tokens) : Option (Element × Tokens) := do
  let (expr,tail) ← if let some first := eat .assign ts then do
    let (t,r) ← term first
    pure (some t,r)
  else some (none,ts)
  return (.field expr,(eat .semi tail).getD tail)

def definition (ts : Tokens) : Option (Definition × Tokens) := do
  let (who,rest) ← owner ts
  let st := if who = Owner.object then none else eat (.word "static") rest
  let rest := st.getD rest
  let g := eat (.word "get") rest
  let s := eat (.word "set") rest
  let (t,rest) ← term (← eat .lb (g.getD (s.getD rest)))
  let rest ← eat .rb rest
  let (elem,tail) ← if g.isSome then do
    pure (Element.getter,← take [.lp,.rp,.lc,.rc] rest)
  else if s.isSome then do
    let (x,tail) ← setterName (← eat .lp rest)
    pure (Element.setter x,← take [.rp,.lc,.rc] tail)
  else do
    guard (who ≠ Owner.object)
    field rest
  return (⟨who,st.isSome,t,elem⟩,← close who tail)

def expected : Tokens → Option (Expected × Tokens)
  | ⟨.word "TypeError",_⟩::rest => some (.typeError,rest)
  | ⟨.word "ReferenceError",_⟩::rest => some (.reference,rest)
  | ⟨.word "Test262Error",_⟩::rest => some (.harness,rest)
  | _ => none

def beginTest (ts : Tokens) : Option (Expected × Tokens) := do
  let (v,rest) ← expected (← take [.word "assert",.dot,.word "throws",.lp] ts)
  return (v,← eat .comma rest)

def endTest : Tokens → Option (Option Text × Tokens)
  | ⟨.comma,_⟩::⟨.text msg,_⟩::rest => do return (some msg,← take [.rp,.semi] rest)
  | ts => do return (none,← take [.rp,.semi] ts)

def anonymous : Nat → Tokens → Option (List Assertion)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (expect,rest) ← beginTest ts
    let (inst,rest) ← definition (← take [.word "function",.lp,.rp,.lc] rest)
    let (msg,tail) ← endTest (← eat .rc rest)
    return ⟨inst,expect,msg⟩::(← anonymous n tail)

def program (setup : Option Binding) (ts : Tokens) : Option Program := do
  if let some tail := eat (.word "function") ts then
    let (x,rest) ← lower tail
    guard (setup.map Binding.name != some x)
    let (inst,rest) ← definition (← take [.lp,.rp,.lc] rest)
    guard (inst.term.name != x)
    let (expect,rest) ← beginTest (← eat .rc rest)
    let (msg,[]) ← endTest (← eat (.word x) rest) | none
    return ⟨setup,some x,[⟨inst,expect,msg⟩]⟩
  let xs ← anonymous 8 ts
  guard (!xs.isEmpty)
  return ⟨setup,none,xs⟩

end Read

def parse (ts : Tokens) : Option Program := do
  if let some (decl,rest) := Read.binding ts then Read.program (some decl) rest
  else Read.program none ts
end JsProof.Test262.Classes.KeyAbrupt
