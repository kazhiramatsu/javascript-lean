import ObjectIntlResultSlots
import Test262PromiseMethodLex

/-!
A fixed counted loop and pure diagnostic template. Parse arbitrary
expected property lists separately from the constructor and its option
bag. Check line restrictions at postfix ++ and consume all source tokens.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlResultOrder
open Values Objects


open Intl.ResultTable (Form Names)
open Intl.Options (ascii)
open PromiseMethod (take)
abbrev Tokens := Runtime.Tokens

structure Program where
  form : Form
  expected : Names
  deriving Repr, Lean.ToExpr

namespace Read
open JsProof.Test262.Runtime (Lexeme)
def dropExact : List Char → List Char → Option (List Char)
  | [],rest => some rest
  | x::xs,y::ys => if x = y then dropExact xs ys else none
  | _::_,[] => none

/-- Both interpolations only read strings in the expected array.
    Optional whitespace or arbitrary user expressions are not accepted. -/
def template := bytes "\"${expected[i-1]}\" precedes \"${expected[i]}\"`"

def token (line : Bool) (c : Char) (rest : List Char) :
    Option (Runtime.Lex.Part × List Char) := do
  match c with
  | '`' => return (.symbol (.word "#precedes"),← dropExact template rest)
  | '<' => return (.symbol (.word "<"),rest)
  | '>' => return (.symbol (.word ">"),rest)
  | _ => PromiseMethod.extra line c rest

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,line,c::cs => do
    let (part,rest) ← token line c cs
    return part.emit line (← scan n part.after rest)

def lexAll (body : String) : Result Tokens :=
  let input := bytes body
  match scan (input.length+1) false input with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported resolvedOptions order token"

def literal : Intl.ResultTable.Literal → Lexeme
  | .str s => .str (ascii s)
  | .number n => .number n
  | .flag b => .word (if b then "true" else "false")

def props : Intl.ResultTable.Fields → Tokens → Option Tokens
  | [],ts => take [.rc,.rp] ts
  | (k,v)::rest,ts => do
    let t ← take [.str (ascii k),.colon,literal v] ts
    match rest,t with
    | [],⟨.rc,_⟩::⟨.rp,_⟩::endTokens => some endTokens
    | _,⟨.comma,_⟩::more => props rest more
    | _,_ => none

def args (f : Form) (ts : Tokens) : Option Tokens :=
  if f.fields.isEmpty then take [.rp] ts
  else do props f.fields (← take [.lb,.rb,.comma,.lc] ts)

def service : List Form → String → Tokens → Option (Form × Tokens)
  | [],_,_ => none
  | f::rest,name,ts =>
    match if f.service.name = name then args f ts else none with
    | some tail => some (f,tail)
    | none => service rest name ts

def constructor : PromiseMethod.Reader Form := fun ts => do
  let ⟨.word name,_⟩::t ← take [.word "const",.word "options",.eq,.word "new",
    .word "Intl",.dot] ts | none
  let (f,tail) ← service [.list,.relative,.word,.currency,.significant,.collate,
    .dayPeriod,.digits,.calendar] name (← take [.lp] t)
  return (f,← take [.dot,.word "resolvedOptions",.lp,.rp,.semi] tail)

/-- The first element is constrained separately. Subsequent entries
    must be comma-separated strings, allowing one trailing comma. -/
def additional : Tokens → Option (Names × Tokens)
  | ⟨.rb,_⟩::tail | ⟨.comma,_⟩::⟨.rb,_⟩::tail => some ([],tail)
  | ⟨.comma,_⟩::⟨.str s,_⟩::rest => do
    let (names,tail) ← additional rest
    return (s::names,tail)
  | _ => none

def assertions (ts : Tokens) : Option Tokens := do
  let ⟨.word kind,_⟩::t ← take [.semi] ts | none
  guard (kind = "const" ∨ kind = "let")
  let t ← take [.word "actual",.eq,.word "Object",.dot,.word "getOwnPropertyNames",.lp,
    .word "options",.rp,.semi] t
  let t ← take [.word "assert",.lp,.word "actual",.dot,.word "indexOf",.lp,
    .str (ascii "locale"),.rp,.word ">",.minus,.number 1] t
  let t ← PromiseMethod.message t
  let ⟨.increment,false⟩::t ← take [.word "for",.lp,.word "var",.word "i",.eq,.number 1,
    .semi,.word "i",.word "<",.word "expected",.dot,.word "length",.semi,.word "i"] t | none
  take [.rp,.lc,.word "assert",.lp,.word "actual",.dot,.word "indexOf",.lp,.word "expected",
    .lb,.word "i",.minus,.number 1,.rb,.rp,.word "<",.word "actual",.dot,.word "indexOf",.lp,
    .word "expected",.lb,.word "i",.rb,.rp,.comma,.word "#precedes",.rp,.semi,.rc] t

end Read

abbrev lexAll := Read.lexAll

def parse (ts : Tokens) : Option Program := do
  let (form,t) ← Read.constructor ts
  let t ← take [.word "const",.word "expected",.eq,.lb,.str (ascii "locale")] t
  let (expected,t) ← Read.additional t
  let [] ← Read.assertions t | none
  return ⟨form,expected⟩

end JsProof.Test262.IntlResultOrder
