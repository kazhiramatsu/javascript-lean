import Test262LiveTerms

/-!
The same callable syntax can be hoisted, installed during evaluation,
or private to a parenthesized expression. Decode it before execution.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleLive
open Values
open JsProof.Test262.Runtime hiding Datum

namespace Parse

def returned : Reader Datum
  | ⟨.rc,_⟩ :: tail => some (.undef,tail)
  | ⟨.word "return",_⟩ :: t@⟨_,false⟩ :: rest => do
    let (d,ts) ← literal (t :: rest)
    match ts with
    | ⟨.semi,_⟩ :: ⟨.rc,_⟩ :: tail
    | ⟨.rc,_⟩ :: tail => return (d,tail)
    | _ => none
  | _ => none

def body (updates : Bool) : Reader Body
  | ⟨.word x,_⟩ :: ⟨.eq,_⟩ :: ts => do
    guard (updates && allowed x)
    let (value,⟨.semi,_⟩ :: after) ← literal ts | none
    let (result,tail) ← returned after
    return (.update x value result,tail)
  | ts => do
    let (d,rest) ← returned ts
    return (.basic d,rest)

def funBody (generator quoted : Bool) : Reader Callable
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.lc,_⟩ :: ts => do
    if generator then
      let (d,rest) ← returned ts
      return (.generator d,rest)
    let (b,rest) ← body (!quoted) ts
    return (.ordinary b,rest)
  | _ => none

def methodValue : Reader Datum
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.lc,_⟩ :: ts => do
    let (d,⟨.rc,_⟩ :: tail) ← returned ts | none
    return (d,tail)
  | _ => none

def classBody : Reader Callable
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: ts => some (.classDecl none none,ts)
  | ⟨.lc,_⟩ :: ⟨.word "valueOf",_⟩ :: ts => do
    let (d,rest) ← methodValue ts
    return (.classDecl (some d) none,rest)
  | ⟨.lc,_⟩ :: ⟨.word "static",_⟩ :: ⟨.word "name",_⟩ :: ts => do
    let (d,rest) ← methodValue ts
    return (.classDecl none (some d),rest)
  | _ => none

inductive Exposure where
  | localDecl | named | primary
  deriving Repr, DecidableEq

def declare (vis : Exposure) (x : String) (d : Declaration) : Code :=
  let first := Cmd.declaration x d
  match vis with
  | .localDecl => [first]
  | .named => [first,.publish x x]
  | .primary => [first,.publish x "default"]

-- Only a declaration introduces its own name in the module. A name in
-- an expression stays private to that expression.
def define (vis : Exposure) (quoted cls gen : Bool) (ts : Tokens) : Option (Code × Tokens) := do
  let pair := binding ts
  guard (pair.isSome || vis == .primary)
  let (label,more) := pair.getD ("default",ts)
  let localName := if quoted || pair.isNone then "*default*" else label
  let (kind,tail) ← if cls then classBody more else funBody gen quoted more
  let code := declare vis localName (.definition label kind (!cls && !quoted))
  if quoted then
    let ⟨.rp,_⟩ :: rest := tail | none
    return (code,← terminate rest)
  return (code,tail)

def definition (vis : Exposure) (quoted : Bool) : Reader Code
  | ⟨.word "function",_⟩ :: ⟨.star,_⟩ :: ts => define vis quoted false true ts
  | ⟨.word "function",_⟩ :: ts => define vis quoted false false ts
  | ⟨.word "class",_⟩ :: ts => define vis quoted true false ts
  | _ => none

def variables (vis : Exposure) (kind : String) (ts : Tokens) : Option (Code × Tokens) := do
  let (x,rest) ← binding ts
  let (rhs,tail) ← match rest with
    | ⟨.eq,_⟩ :: more => do
      let (e,tail) ← expression more
      pure (some e,tail)
    | _ => do
      guard (kind != "const")
      pure (none,rest)
  let d := if kind == "var" then Declaration.variable rhs
    else .lexical (kind == "const") (rhs.getD (.literal .undef))
  return (declare vis x d,← terminate tail)

def declaration (vis : Exposure) (ts : Tokens) : Option (Code × Tokens) := do
  if let ⟨.word kind,_⟩ :: tail := ts then
    if ["var","let","const"].contains kind then return ← variables vis kind tail
  definition vis false ts

def primary : Reader Code
  | ⟨.lp,_⟩ :: ts => definition .primary true ts
  | ts => do
    if let some parsed := definition .primary false ts then return parsed
    let (expr,tail) ← expression ts
    return (declare .primary "*default*" (.lexical true expr),← terminate tail)

end Parse

end JsProof.Test262.ModuleLive
