import Test262ModuleAsyncLex

/-!
The reader consumes all tokens before checking a run. Bindings are
strict Module identifiers. Assertion messages in this grammar are string
literals. Promise handlers are unary arrows with a single multiplication.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleAsync
open Values

namespace Read

def funDecl (ts : Tokens) : Option (String × Datum × Tokens) := do
  let (f,t) ← name ts
  let t ← take [.lp,.rp,.lc,.word "return"] t
  guard (sameLine t)
  let (v,t) ← literal t
  return (f,v,← take [.semi,.rc] t)

def constructor (ts : Tokens) : Option (Expr × Tokens) := do
  let (a,b,t) ← signature ts
  let (f,t) ← name t
  guard (f == a || f == b)
  let (v,t) ← literal (← take [.lp] t)
  return (.construct (f == b) v,← take [.rp,.semi,.rc,.rp] t)

def inspect (ts : Tokens) : Option (Expr × Tokens) := do
  let ⟨.word c,_⟩ :: t ← take [.word "new",.lp,.word "await"] ts | none
  guard (["Number","String","Boolean","Array","Set","Map"].contains c)
  let ⟨.word memberName,_⟩ :: t ← take [.rp,.rp,.dot] t | none
  if memberName == "valueOf" then
    return (.inspect c memberName,← take [.lp,.rp] t)
  guard (memberName == "length" || memberName == "size")
  return (.inspect c memberName,t)

def links : Nat → Expr → Reader Expr
  | 0,_,_ => none
  | n+1,e,⟨.dot,_⟩ :: ⟨.word "then",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (x,t) ← name ts
    let ⟨.arrow,false⟩ :: ⟨.word y,_⟩ :: ⟨.star,_⟩ :: ⟨.number k,_⟩ :: ⟨.rp,_⟩ :: t := t | none
    guard (x == y)
    links n (.chain e k) t
  | _+1,e,ts => some (e,ts)

def atom (ts : Tokens) : Option (Expr × Tokens) := do
  if let some (v,t) := literal ts then return (.value (.literal v),t)
  match ts with
  | ⟨.word "this",_⟩ :: t => return (.value (.literal .undef),t)
  | ⟨.lc,_⟩ :: t =>
    let (k,t) ← object t
    return (.allocate k,t)
  | ⟨.word "/./g",_⟩ :: t => return (.allocate .regexp,t)
  | ⟨.word "Symbol",_⟩ :: t =>
    return (.allocate .symbol,← take [.lp,.rp] t)
  | ⟨.word "function",_⟩ :: t =>
    let (_,v,t) ← funDecl t
    return (.allocate (.function v),t)
  | ⟨.word "new",_⟩ :: ⟨.word "Test262Error",_⟩ :: t =>
    return (.allocate .error,← take [.lp,.rp] t)
  | ⟨.word "new",_⟩ :: ⟨.word "Promise",_⟩ :: ⟨.lp,_⟩ :: t => constructor t
  | ⟨.word "Promise",_⟩ :: ⟨.dot,_⟩ :: ⟨.word m,_⟩ :: ⟨.lp,_⟩ :: t =>
    guard (m == "resolve" || m == "reject")
    let (v,t) ← input t
    links (t.length+1) (.promise (m == "reject") v) (← take [.rp] t)
  | ⟨.lp,_⟩ :: t => inspect t
  | _ =>
    let (x,t) ← name ts
    match t with
    | ⟨.dot,_⟩ :: more =>
      let (key,rest) ← name more
      return (.read x key,rest)
    | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: rest => return (.invoke x,rest)
    | _ => return (.value (.name x),t)

def expr : Reader Expr
  | ⟨.word "await",_⟩ :: ts => do
    let (e,t) ← expr ts
    return (.wait e,t)
  | ⟨.word "void",_⟩ :: ts => do
    let (e,t) ← expr ts
    return (.discard e,t)
  | ts => atom ts

def assertion (ts : Tokens) : Option (Code × Tokens) := do
  let ⟨.dot,_⟩ :: ⟨.word m,_⟩ :: ⟨.lp,_⟩ :: t := ts | none
  guard (m == "sameValue" || m == "notSameValue")
  let (a,t) ← expr t
  let (b,t) ← expr (← take [.comma] t)
  let t := match t with
    | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: more => more
    | _ => t
  return (.observe (m == "sameValue") a b,← take [.rp,.semi] t)

-- Only after a declaration initialized with an object literal and
-- before a statement that cannot continue the initializer expression.
def declEnd (e : Expr) (ts : Tokens) : Option Tokens :=
  match e,ts with
  | .allocate _, ⟨.word x,true⟩ :: _ =>
    if x == "var" || x == "assert" || x == "try" then some ts else none
  | _,_ => take [.semi] ts

def statement (top : Bool) (ts : Tokens) : Option (Code × Tokens) := do
  match ts with
  | ⟨.word "function",_⟩ :: t =>
    guard top
    let (x,v,t) ← funDecl t
    return (.function x v,t)
  | ⟨.word "var",_⟩ :: t =>
    let (x,t) ← name t
    if let some rest := take [.semi] t then return (.declare x none,rest)
    let (e,t) ← expr (← take [.eq] t)
    return (.declare x (some e),← declEnd e t)
  | ⟨.word "assert",_⟩ :: t => assertion t
  | ⟨.word "$DONE",_⟩ :: ⟨.lp,_⟩ :: t =>
    if let ⟨.str msg,_⟩ :: tail := t then
      guard (!msg.isEmpty)
      return (.done (some msg),← take [.rp,.semi] tail)
    return (.done none,← take [.rp,.semi] t)
  | ⟨.word "await",_⟩ :: _ | ⟨.word "void",_⟩ :: _ =>
    let (e,t) ← expr ts
    return (.expr e,← take [.semi] t)
  | _ =>
    let (x,t) ← name ts
    if let some t := take [.eq] t then
      let (e,t) ← expr t
      return (.assign x e,← take [.semi] t)
    let (effect,t) ← edit t
    return (.edit x effect,← take [.semi] t)

-- Handler bodies permit statements but no further catch scopes.
-- Closures created in a handler may not capture its parameter.
def block : Nat → Bool → Bool → Reader Code
  | 0,_,_,_ => none
  | _+1,_,_,[] => some (.skip,[])
  | _+1,_,_,⟨.rc,l⟩ :: ts => some (.skip,⟨.rc,l⟩ :: ts)
  | n+1,top,canCatch,⟨.word "try",_⟩ :: ts => do
    guard canCatch
    let (a,t) ← block n false true (← take [.lc] ts)
    let (x,t) ← name (← take [.rc,.word "catch",.lp] t)
    let (b,t) ← block n false false (← take [.rp,.lc] t)
    let (c,t) ← block n top canCatch (← take [.rc] t)
    return (.seq (.attempt a x b) c,t)
  | n+1,top,canCatch,⟨.word "if",_⟩ :: ts => do
    let (cond,t) ← expr (← take [.lp] ts)
    let (a,t) ← block n false canCatch (← take [.rp,.lc] t)
    let (b,t) ← match (← take [.rc] t) with
      | ⟨.word "else",_⟩ :: more => do
        let (b,t) ← block n false canCatch (← take [.lc] more)
        pure (b,← take [.rc] t)
      | t => pure (.skip,t)
    let (c,t) ← block n top canCatch t
    return (.seq (.branch cond a b) c,t)
  | n+1,top,canCatch,ts => do
    let (a,t) ← statement top ts
    let (c,t) ← block n top canCatch t
    return (.seq a c,t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (code,[]) ← Read.block (ts.length+1) true true ts | none
  guard code.valid
  return code

end JsProof.Test262.ModuleAsync
