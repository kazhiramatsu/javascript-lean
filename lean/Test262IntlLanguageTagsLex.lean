import Test262IntlRejectSyntax
import ObjectIntlLanguageEntry

/-!
A strict Script lexer for the fixed invalid-tag assertion shapes.
Prefix and suffix in diagnostics must be printable literal ASCII. Exactly
one interpolation is admitted and it is a single identifier. The reader
checks the identifier against the local binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLanguageTags
open Values Objects


open Intl.LocaleEntry (Request)
abbrev Tokens := Runtime.Tokens

inductive Program where
  | localeTypes (items : List Request)
  | displayNull
  | localeList (tags : List Text)
  | localeTable
  | canonical
  | roster (source : Option (List Text))
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .localeTable | .canonical | .roster _ => true
  | _ => false

private def literal (c : Char) :=
  decide (32 ≤ c.toNat ∧ c.toNat < 127) && c != '\\' && c != '$' && c != '`'

private def messageEnd : List Char → Option (List Char)
  | [] => none
  | '`'::rest => some rest
  | c::rest => if literal c then messageEnd rest else none

private def message : List Char → Option (String × List Char)
  | [] => none
  | '$'::'{'::c::cs => do
    let (.symbol (.word name),'}'::t) ← Runtime.Lex.read false false c cs | none
    return (name,← messageEnd t)
  | c::cs => if literal c then message cs else none

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'`'::cs => do
    let (name,t) ← message cs
    return ⟨.word "#substitution",line⟩::⟨.word name,false⟩::(← scan n false t)
  | n+1,line,'<'::cs => do
    return ⟨.word "#lt",line⟩::(← scan n false cs)
  | n+1,line,c::cs => do
    let (part,rest) ← PromiseMethod.extra line c cs
    return part.emit line (← scan n part.after rest)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 32768 then reject "syntax" "large language tag script"
  else match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported language tag token"
  | some ts => .ok ts

namespace Read
open PromiseMethod (take)
open IntlConstruction.Read (prefixType)
open IntlReject.Read (endBody endAssert throws)

def ctor (message : String) (t : Tokens) : Option Tokens := do
  take [.word "new",.word "Intl",.dot,.word "Locale",.lp] (← throws message t)

def operand : Tokens → Option (Request × Tokens)
  | ⟨.rp,l⟩::t => some (.omitted,⟨.rp,l⟩::t)
  | ⟨.word "Infinity",_⟩::t => some (.tag (.primitive (.number .posInfinity)),t)
  | ⟨.word "NaN",_⟩::t => some (.tag (.primitive (.number .nan)),t)
  | ⟨.word "undefined",_⟩::t => some (.tag .undef,t)
  | t => do
    let (x,t) ← IntlReject.Read.leaf t
    return (.tag x,t)

def rows : Nat → Tokens → Option (List Request)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← operand (← ctor "TypeError" t)
    let t ← endAssert (← endBody t)
    return x::(← rows n t)

def prefixLocale (ts : Tokens) : Option Tokens := do
  let (.locale,t) ← prefixType ts | none
  return t

def localeTypes (ts : Tokens) : Option Program := do
  let rs ← rows 8 (← prefixLocale ts)
  guard (rs.countP (fun r => r.subject == .symbol Symbols.firstFree) ≤ 1)
  return .localeTypes rs

def display (ts : Tokens) : Option Program := do
  let t ← take [.word "new",.word "Intl",.dot,.word "DisplayNames",.lp,.word "null"]
    (← throws "TypeError" ts)
  let [] ← endAssert (← endBody t) | none
  return .displayNull
end Read
end JsProof.Test262.IntlLanguageTags
