import Test262ClassGrammarSyntax

/-!
A class member reader using the shared class token stream. Only a bare
field can end before a generator star. An initializer cannot do so because
multiplication can continue it. Accessor names are distinguished from
contextual get and set. A nested class is restricted to one private method.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Grammar
open Values Objects

namespace Reader

def take : List Kind → Tokens → Option Tokens
  | [],ts => some ts
  | k::ks,ts => do take ks (← eat k ts)

def classId (ts : Tokens) : Option (String × Tokens) := do
  let (x,rest) ← word ts
  guard (className x)
  return (x,rest)

def label : Read (String × Bool)
  | ⟨.word s,_⟩::ts => some ((s,false),ts)
  | ⟨.hidden s,_⟩::ts => some ((s,true),ts)
  | _ => none

def arg (ts : Tokens) : Option (String × Tokens) := do
  let (x,rest) ← word ts
  guard (identifier x)
  return (x,rest)

def args : Read (Option String)
  | ⟨.rp,_⟩::ts => some (none,ts)
  | ts => do
    let (x,rest) ← arg ts
    return (some x,← eat .rp rest)

def nested (ts : Tokens) : Option (Nested × Tokens) := do
  let (x,rest) ← classId (← eat (.word "class") ts)
  let ⟨.hidden m,_⟩::tail ← eat .lc rest | none
  return (⟨x,m⟩,← take [.lp,.rp,.lc,.rc,.rc,.rc] tail)

def method (gen : Bool) (ts : Tokens) : Option (Form × Tokens) := do
  let (param,rest) ← args (← eat .lp ts)
  let rest ← eat .lc rest
  if gen then return (.generator param,← eat .rc rest)
  if let some tail := eat .rc rest then return (.ordinary param,tail)
  guard param.isNone
  let (code,tail) ← nested rest
  return (.nested code,tail)

def getter : Read Form
  | ⟨.rc,_⟩::rest => some (.getter none,rest)
  | ⟨.word "return",_⟩::⟨.natural n,false⟩::rest => do
    return (.getter (some n),← take [.semi,.rc] rest)
  | _ => none

def accessor (get : Bool) (ts : Tokens) : Option (Form × Tokens) := do
  let rest ← eat .lp ts
  if get then return ← getter (← take [.rp,.lc] rest)
  let (x,tail) ← arg rest
  return (.setter x,← take [.rp,.lc,.rc] tail)

def field : Read Form
  | ⟨.assign,_⟩::⟨.natural n,_⟩::ts => do
    return (.field (some n),← terminate ts)
  | ⟨.times,true⟩::rest => some (.field none,⟨.times,true⟩::rest)
  | ts => do return (.field none,← terminate ts)

def modifier (s : String) : Tokens → Option Tokens
  | ⟨.word k,_⟩::ts =>
    if s != k then none
    else match ts with
    | ⟨.word _,_⟩::_ | ⟨.hidden _,_⟩::_ => some ts
    | ⟨.times,_⟩::_ => if s == "static" then some ts else none
    | _ => none
  | _ => none

def entry (ts : Tokens) : Option (Entry × Tokens) := do
  let st := modifier "static" ts
  let rest := st.getD ts
  let g := modifier "get" rest
  let s := modifier "set" rest
  let star := eat .times rest
  let ((name,hidden),tail) ← label (g.getD (s.getD (star.getD rest)))
  let (form,tail) ← if g.isSome || s.isSome then accessor g.isSome tail
    else if star.isSome || (eat .lp tail).isSome then method star.isSome tail
    else field tail
  return (⟨name,hidden,st.isSome,form⟩,tail)

def entries : Nat → Read (List Entry)
  | _,⟨.rc,_⟩::rest => some ([],rest)
  | 0,_ => none
  | n+1,⟨.semi,_⟩::rest => entries n rest
  | n+1,ts => do
    let (item,rest) ← entry ts
    let (more,tail) ← entries n rest
    return (item::more,tail)

def declaration (ts : Tokens) : Option (Declaration × Tokens) := do
  let expr := eat (.word "var") ts
  let (name,rest) ← classId (← if let some rest := expr then some rest else eat (.word "class") ts)
  let rest ← if expr.isSome then take [.assign,.word "class",.lc] rest else eat .lc rest
  let (elements,rest) ← entries 32 rest
  let tail ← if expr.isSome then eat .semi rest else some rest
  return (⟨name,expr.isSome,elements⟩,tail)

def declarations : Nat → Read (List Declaration)
  | 0,_ => none
  | n+1,ts => do
    let some (d,rest) := declaration ts | return ([],ts)
    let (later,tail) ← declarations n rest
    return (d::later,tail)

end Reader
end JsProof.Test262.Classes.Grammar
