import Test262AsyncParamsRead
import Test262AsyncDelegateForm

/-!
A target either denotes the function directly or the named method on
a fresh object, class, or prototype. The same target must be used at
the invocation and any read of the function length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncParams.Read
open JsProof.Test262.Runtime (Lexeme)
open Destructuring.Read (take)

structure Site where
  form : Form
  signature : Definition
  path : List Lexeme
  hasRef : Bool

def callableName (x : String) : Bool := x == "ref" || x == "f"

def direct (g : Bool) (place : Placement) (name : String) (d : Definition) : Site :=
  ⟨⟨g,place⟩,d,[.word name],name == "ref"⟩

def declaration : Reader Site
  | ⟨.word "async",_⟩::⟨.word "function",false⟩::ts => do
    let star := take [.star] ts
    let ⟨.word x,_⟩::rest := star.getD ts | none
    guard (callableName x)
    let (d,ts) ← signature false rest
    return (direct star.isSome .declaration x d,ts)
  | _ => none

def expression (ts : Tokens) : Option (Site × Tokens) := do
  let ⟨.word "var",_⟩::⟨.word x,_⟩::ts := ts | none
  guard (callableName x)
  let alias := take [.semi,.word x] ts
  let ⟨k,false⟩::ts ← take [.eq,.word "async"] (alias.getD ts) | none
  match k with
  | .lp =>
    let (d,ts) ← signature true (⟨.lp,false⟩::ts)
    return (direct false .arrow x d,← AsyncDelegate.statementEnd ts)
  | .word "function" =>
    let star := take [.star] ts
    let ts := star.getD ts
    let named := take [.word (if star.isSome then "g" else x)] ts
    let (d,ts) ← signature false (named.getD ts)
    return (direct star.isSome (.expression named.isSome) x d,← AsyncDelegate.statementEnd ts)
  | _ => none

def method (ts : Tokens) : Option (Bool × Definition × Tokens) := do
  let ⟨.word "async",_⟩::⟨k,false⟩::rest := ts | none
  let ts ← match k with
    | .star => take [.word "method"] rest
    | .word "method" => some rest
    | _ => none
  let (d,ts) ← signature false ts
  return (decide (k = .star),d,← take [.rc] ts)

def extract (g : Bool) (place : Placement) (d : Definition) (path : List Lexeme)
    (ts : Tokens) : Option (Site × Tokens) := do
  if let some more := take ([Lexeme.word "var",.word "ref",.eq] ++ path ++ [.semi]) ts then
    return (direct g place "ref" d,more)
  return (⟨⟨g,place⟩,d,path,false⟩,ts)

def object (ts : Tokens) : Option (Site × Tokens) := do
  let ⟨.word "var",_⟩::⟨.word owner,_⟩::ts := ts | none
  guard (owner = "obj" ∨ owner = "__obj")
  let (g,d,ts) ← method (← take [.eq,.lc] ts)
  extract g (.objectMethod owner) d [.word owner,.dot,.word "method"]
    (← AsyncDelegate.statementEnd ts)

def classBody (ts : Tokens) : Option (Site × Tokens) := do
  let expr := take [.word "var",.word "C",.eq] ts
  let ts ← if let some more := expr then take [.word "class",.lc] more
    else take [.word "class",.word "C",.lc] ts
  let static := take [.word "static"] ts
  let (g,d,ts) ← method (static.getD ts)
  let ts ← if expr.isSome then AsyncDelegate.statementEnd ts else some ts
  let owner : List Lexeme := if static.isSome then [.word "C"] else [.word "C",.dot,.word "prototype"]
  extract g (.classMethod expr.isSome static.isSome) d (owner ++ [.dot,.word "method"]) ts

def site (ts : Tokens) : Option (Site × Tokens) :=
  declaration ts <|> expression ts <|> object ts <|> classBody ts

end JsProof.Test262.AsyncParams.Read
