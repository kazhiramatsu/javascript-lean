import Test262IntlConstructionSyntax

/-!
Primitive, immutable string option lists and forEach callback headers.
String-valued assertion messages can have a single interpolation of
the callback's argument. No other expression is admitted there.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDisplay
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Objects.Intl (Service)
abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

private def template : List Char → Option (String × List Char)
  | '$'::'{'::c::rest => do
    let (.symbol (.word name),'}'::'`'::tail) ← Runtime.Lex.read false false c rest | none
    return (name,tail)
  | c::tail =>
    if c = '$' || c = '`' || c = '\\' || c.toNat < 32 || 126 < c.toNat then none
    else template tail
  | [] => none

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'`'::cs => do
    let (name,t) ← template cs
    return ⟨.word "#template",line⟩::⟨.word name,false⟩::(← scan n false t)
  | n+1,line,c::cs => do
    let (part,rest) ← Runtime.Lex.read false line c cs
    return part.emit line (← scan n part.after rest)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 65536 then reject "syntax" "large Intl option list" else
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported Intl option list token"
  | some ts => .ok ts

structure Program where
  service : Service
  name : String
  values : List Objects.Value
  types : Option (List Objects.Value)
  deriving Repr, Lean.ToExpr

namespace Read
open PromiseMethod (take)

def item : Reader Objects.Value
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.str text,_⟩::t => some (.primitive (.text text),t)
  | _ => none

def items : Nat → Reader (List Objects.Value)
  | _,⟨.rb,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← item ts
    if let ⟨.rb,_⟩::t := t then return ([x],t)
    let ⟨.comma,_⟩::t := t | none
    let (xs,rest) ← items n t
    return (x::xs,rest)

def declare (kind name : String) (ts : Tokens) : Option (List Objects.Value × Tokens) := do
  let (values,t) ← items ts.length (← take [.word kind,.word name,.eq,.lb] ts)
  return (values,← take [.semi] t)

def loop (binding : String) (ts : Tokens) : Option Tokens := do
  let ⟨.arrow,false⟩::t ← take [.word (binding ++ "s"),.dot,.word "forEach",.lp,.word binding] ts | none
  take [.lc] t

def close := take [.rc,.rp,.semi]

def field : String → Option String
  | "localeMatchers" => some "localeMatcher"
  | "fallbacks" => some "fallback"
  | "styles" => some "style"
  | "languageDisplays" => some "languageDisplay"
  | "types" => some "type"
  | _ => none
end Read

end JsProof.Test262.IntlDisplay
