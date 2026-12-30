import ObjectIntlUnicodeKeysCanonical
import Test262IntlKeywordLex

/-!
Check both loop bounds, prefix counters, exact alphabets and templates,
the repeated comparisons and final calls. No line terminator is allowed
between either restricted keyword and its expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlUnicodeKeys
open Values Objects


open Intl.UnicodeKeys (Form alphabet digits)
open Intl.Options (ascii)
open PromiseMethod (take sameLine)
abbrev Tokens := Runtime.Tokens

structure Program where
  form : Form
  tests : List Text
  deriving Repr, Lean.ToExpr, DecidableEq

namespace Read
abbrev Words := List Runtime.Lexeme
abbrev template := IntlKeyword.Read.template

def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '|','|' :: more => some (.symbol (.word "#or"),more)
  | _,_ => IntlKeyword.Read.piece line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,c :: cs => do
    let (part,more) ← piece line c cs
    let tail ← scan n part.after more
    return part.emit line tail

def loop (i array : String) : Words :=
  [.word "for",.lp,.word "let",.word i,.eq,.number 0,.semi,.word i,.word "#<",
    .word array,.dot,.word "length",.semi,.increment,.word i,.rp,.lc]

def generator (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.star,.word "ukeys",.lp,.rp,.lc,
    .word "const",.word "lowerAlpha",.eq,.str alphabet,.semi,
    .word "const",.word "lowerAlphanum",.eq,.word "lowerAlpha",.plus,.str digits,.semi] ts
  let t ← take (loop "i" "lowerAlphanum" ++ loop "j" "lowerAlpha" ++ [.word "yield"]) t
  guard (sameLine t)
  take [.word "lowerAlphanum",.lb,.word "i",.rb,.plus,
    .word "lowerAlpha",.lb,.word "j",.rb,.semi,.rc,.rc,.rc] t

def comparisons : Nat → Tokens → Option (List Text × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let ⟨.str value,_⟩::t ← take [.word "ukey",.same] ts | none
    if let ⟨.semi,_⟩::⟨.rc,_⟩::rest := t then return ([value],rest)
    let (vs,rest) ← comparisons n (← take [.word "#or"] t)
    return (value::vs,rest)

def table (ts : Tokens) : Option (Program × Tokens) := do
  if let ⟨.word "function",_⟩::_ := ts then
    let t ← take [.word "function",.word "hasAlias",.lp,.word "ukey",.rp,.lc,.word "return"] ts
    guard (sameLine t)
    let (tests,rest) ← comparisons 5 t
    return (⟨.yes,tests⟩,rest)
  return (⟨.truth,[]⟩,ts)

def input : Form → String
  | .truth => "en-u-${ukey}-true"
  | .yes => "en-u-${ukey}-yes"

def normalized : Form → Words
  | .truth => [template "en-u-${ukey}"]
  | .yes => [.word "hasAlias",.lp,.word "ukey",.rp,.word "#?",
    template "en-u-${ukey}",.colon,.word "localeId"]

def observation : Words := IntlKeyword.Read.same ++ IntlKeyword.Read.construct ++
  [.word "localeId",.rp,.dot,.word "toString",.lp,.rp,.comma,.word "normalizedLocaleId",.comma,
   template "new Intl.Locale(\"${localeId}\").toString() must be \"${normalizedLocaleId}\"",.rp,.semi,.rc]

end Read

def lexAll (body : String) : Result Tokens :=
  match Read.scan (body.utf8ByteSize+1) false (bytes body) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Unicode key token"

def parse (ts : Tokens) : Option Program := do
  let (p,t) ← Read.table (← Read.generator ts)
  let t ← take [.word "for",.lp,.word "let",.word "ukey",.word "of",.word "ukeys",.lp,.rp,.rp,.lc,
    .word "const",.word "localeId",.eq,Read.template (Read.input p.form),.semi,
    .word "const",.word "normalizedLocaleId",.eq] t
  let [] ← take (Read.normalized p.form ++ [.semi] ++ Read.observation) t | none
  return p
end JsProof.Test262.IntlUnicodeKeys
