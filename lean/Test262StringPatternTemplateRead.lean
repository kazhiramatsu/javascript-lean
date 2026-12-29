import Test262StringPatternTemplateRun
import Test262StringPatternCursorRead

/-! Fragment with one retained RegExp, a fixed String subject and
a sequence of independent strict text assertions. The diagnostic
expression, when present, is also parsed and its names checked. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.StringPatternTemplate
open TypedArrayBrands (Reader Tokens)
open Values (Text)
open StringPattern.Parser (primitive restricted safe)
open StringPatternReplace (Source)

abbrev lexAll := RegExpScan.lexAll

structure Names where
  saved : Option String
  value : Text
  regexp : String

def pattern : Reader Source
  | .word "new"::.word "RegExp"::.lp::.text s::.rp::t => some (.constructed s,t)
  | .word raw::t => do return (.literal (← RegExpIdentitySpace.literal raw),t)
  | _ => none

def declaration : Reader (String × Source)
  | .word "var"::.word id::.gt::t => do
    guard (safe id)
    let (a,.semi::t) ← pattern t | none
    return ((id,a),t)
  | _ => none

def declarations (ts : Tokens) : Option ((Names × Source) × Tokens) := do
  if let some ((id,s),t) := StringPatternCursor.subject ts then
    let ((name,a),tail) ← declaration t
    guard (safe id && id != name)
    return ((⟨some id,s,name⟩,a),tail)
  let ((name,a),.word "if"::.lp::.text s::t) ← declaration ts | none
  return ((⟨none,s,name⟩,a),.word "if"::.lp::.text s::t)

def base (n : Names) : Tokens → Option Tokens
  | .word id::t => if n.saved == some id then some t else none
  | .text s::t => if n.saved.isNone && n.value == s then some t else none
  | _ => none

def left (n : Names) (ts : Tokens) : Option Tokens := do
  let .dot::.word "replace"::.lp::.word id::.comma::t ← base n ts | none
  guard (n.regexp == id)
  return t

def operand : Reader Expr
  | .text s::.sign false::t => do
    let (d,t) ← primitive t
    return (.plus s d,t)
  | t => do
    let (d,t) ← primitive t
    return (.value d,t)

def call (n : Names) : Reader Expr := fun ts => do
  let (v,.rp::t) ← operand (← left n ts) | none
  return (v,t)

def message (n : Names) : Tokens → Option Tokens
  | .rp::.semi::.rc::t => some t
  | .sign false::.lp::t => do
    let (_,.rp::.rp::.semi::.rc::t) ← call n t | none
    return t
  | .sign false::t => do
    let (_,.rp::.semi::.rc::t) ← call n t | none
    return t
  | _ => none

def row (n : Names) : Reader Row
  | .word "if"::.lp::t => do
    let (v,.word "!=="::.text s::.rp::.lc::.word "throw"::.word "new"::
        .word "Test262Error"::.lp::.text _::t) ← call n t | none
    return (⟨v,s⟩,← message n t)
  | _ => none

def rows (n : Names) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | k+1,t => do
    let (q,t) ← row n t
    return q::(← rows n k t)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts)
  let ((n,regexp),t) ← declarations (ts.map Lex.Token.kind)
  let rs ← rows n 16 t
  guard (!rs.isEmpty)
  return ⟨n.value,regexp,rs⟩

end JsProof.Test262.StringPatternTemplate
