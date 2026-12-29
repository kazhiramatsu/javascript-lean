import Test262StringPatternLoop
import Test262RegExpIdentitySpace
import Test262StringPatternSyntax

/-! The failure branch contains a literal message and optional
concatenations with the current loop index and a match projection.
Check every occurrence and reject unknown names and trailing input. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.StringPatternFields
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringPatternValues (Field Expected Row Operation)
open StringPattern (Pattern)
open StringPattern.Parser (safe primitive)

structure Names where
  text : String
  array : Option String := none
  regexp : Option String := none

def Names.fresh (n : Names) (id : String) :=
  safe id && n.text != id && n.array != some id && n.regexp != some id

def argument (n : Names) (ts : Tokens) : Option (Pattern × Tokens) := do
  if let some (d,t) := primitive ts then return (.primitive d,t)
  let .word name::t := ts | none
  if n.regexp == some name then return (.localVar,t)
  return (.literal (← RegExpIdentitySpace.literal name),t)

def result (n : Names) : Reader Pattern
  | .word id::.dot::.word "match"::.lp::xs => do
    guard (n.text = id)
    match xs with
    | .rp::t => return (.primitive .undef,t)
    | _ =>
      let (p,.rp::t) ← argument n xs | none
      return (p,t)
  | _ => none

def field (i : Option String) : Reader Field
  | .dot::.word "length"::t => some (.length,t)
  | .dot::.word "input"::t => some (.input,t)
  | .dot::.word "index"::t => some (.index,t)
  | .lb::.decimal k::.rb::t => if k ≤ 65535 then some (.slot k,t) else none
  | .lb::.word k::.rb::t => if i == some k then some (.cursor,t) else none
  | _ => none

def rhs (n : Names) (ts : Tokens) : Option (Expected × Tokens) := do
  if let some (d,t) := primitive ts then return (.constant d,t)
  match ts with
  | .word "void"::.decimal 0::t => return (.constant .undef,t)
  | .word obj::.dot::.word "lastIndexOf"::.lp::.text q::.rp::t =>
    guard (obj = n.text)
    return (.last q,t)
  | .word obj::t =>
    if obj == n.text then return (.subject,t)
    guard (n.array == some obj)
    let (ref,t) ← field none t
    match ref with
    | .length | .slot _ => return (.array ref,t)
    | _ => none
  | _ => none

def message (n : Names) (i : Option String) : Nat → Tokens → Option Tokens
  | _,.rp::.semi::.rc::t => some t
  | k+1,.sign false::.word j::.sign false::.text _::t => do
    guard (i == some j)
    message n i k t
  | _+1,.sign false::t => do
    let (_,t) ← result n t
    let (_,.rp::.semi::.rc::t) ← field i t | none
    return t
  | _,_ => none

def failure (n : Names) (i : Option String) : Tokens → Option Tokens
  | .rp::.lc::.word "throw"::.word "new"::.word "Test262Error"::.lp::.text _::t =>
    message n i 10 t
  | _ => none

def one (n : Names) : Reader Row
  | .word "if"::.lp::t => do
    let (p,t) ← result n t
    let (whereAt,.word "!=="::t) ← field none t | none
    let (want,t) ← rhs n t
    return (⟨p,whereAt,want⟩,← failure n none t)
  | _ => none

def each (n : Names) : Reader Pattern
  | .word "for"::.lp::.word "var"::.word i::.gt::.decimal 0::.semi::
      .word test::.logical .coalesce::.word bound::.dot::.word "length"::
      .semi::.word update::.question::.rp::.lc::.word "if"::.lp::t => do
    guard (n.fresh i && i == test && i == update && n.array == some bound)
    let (p,.lb::.word left::.rb::.word "!=="::.word target::.lb::.word right::.rb::t) ←
      result n t | none
    guard (left = i ∧ right = i ∧ target = bound)
    let .rc::tail ← failure n (some i) t | none
    return (p,tail)
  | _ => none

def statements (n : Names) : Nat → Tokens → Option (List Operation)
  | _,[] => some []
  | k+1,.word "if"::ts => do
    let (r,t) ← one n (.word "if"::ts)
    return .one r::(← statements n k t)
  | _+1,t => do
    let (p,[]) ← each n t | none
    return [.each p]
  | _,_ => none

def items : Nat → Reader (List Datum)
  | _,.rb::ts => some ([],ts)
  | k+1,t => do
    let (x,t) ← primitive t
    match t with
    | .rb::xs => return ([x],xs)
    | .comma::xs =>
      let (tail,rest) ← items k xs
      return (x::tail,rest)
    | _ => none
  | _,_ => none

end JsProof.Test262.StringPatternFields
