import Test262StringPatternMatchRead
import Test262StringPatternCursorRun

/-! The array and the expression are allocated in source order.
A subject declared after the expression cannot be consulted by an
earlier lastIndex write. All three bindings are distinct. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
namespace JsProof.Test262.StringPatternCursor
open TypedArrayBrands (Tokens Reader)
open StringPatternFields (items statements)
open StringPattern.Parser (safe restricted)
open Values (Text Datum)

abbrev lexAll := RegExpScan.lexAll

def subject : Reader (String × Text)
  | .word "var"::.word id::.gt::.text s::.semi::t => some ((id,s),t)
  | _ => none

def table : Reader (String × List Datum)
  | .word "var"::.word id::.gt::.lb::t => do
    let (xs,.semi::t) ← items 64 t | none
    return ((id,xs),t)
  | _ => none

def pattern : Reader (String × RegExpSyntax.Literal)
  | .word "var"::.word id::.gt::.word raw::.semi::t => do
    let lit ← RegExpIdentitySpace.literal raw
    return ((id,lit),t)
  | _ => none

def rhs (text : Option String) : Reader Position
  | .decimal n::.semi::t => do
    guard (n ≤ 65535)
    return (.fixed n,t)
  | .word id::.dot::.word "length"::.semi::t => do
    guard (text == some id)
    return (.length,t)
  | .word id::.dot::.word "lastIndexOf"::.lp::.text q::.rp::t => do
    guard (text == some id)
    match t with
    | .semi::xs => return (.last q false,xs)
    | .sign false::.decimal 1::.semi::xs => return (.last q true,xs)
    | _ => none
  | _ => none

def cursor (rx : String) (text : Option String) : Reader (Option Position)
  | .word id::.dot::.word "lastIndex"::.gt::t => do
    guard (id == rx)
    let (p,xs) ← rhs text t
    return (some p,xs)
  | t => some (none,t)

def finish (s : String × Text) (a : String × List Datum) (r : String × RegExpSyntax.Literal)
    (p : Option Position) (t : Tokens) : Option Program := do
  guard (safe s.1 && safe a.1 && safe r.1 && s.1 != a.1 && s.1 != r.1 && a.1 != r.1 && !t.isEmpty)
  let ops ← statements ⟨s.1,some a.1,some r.1⟩ 20 t
  return ⟨a.2,s.2,r.2,p,ops⟩

def early (s : String × Text) (a : String × List Datum) (t : Tokens) : Option Program := do
  let (r,t) ← pattern t
  let (p,t) ← cursor r.1 (some s.1) t
  finish s a r p t

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts)
  let t := ts.map Lex.Token.kind
  if let some (s,xs) := subject t then
    let (a,ys) ← table xs
    early s a ys
  else
    let (a,xs) ← table t
    if let some (s,ys) := subject xs then
      early s a ys
    else
      let (r,ys) ← pattern xs
      let (p,zs) ← cursor r.1 none ys
      let (s,tail) ← subject zs
      finish s a r p tail

end JsProof.Test262.StringPatternCursor
