import Test262IntlListRenderLocale

/-!
Only three prescribed diagnostic templates are recognized. Their internal substitutions use local variables. The internal lexeme labels contain punctuation and cannot be forged by JS IdentifierName text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlListRender
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Options (ascii)
abbrev Tokens := Runtime.Tokens

namespace Read
def template (field : String) :=
  "${message}: " ++ (if field = "length" then field else "parts[${i}]." ++ field) ++ "`"

def matchesAt (s : List Char) (k : String) : Option (Runtime.Lex.Part × List Char) :=
  let code := bytes (template k)
  if s.take code.length = code then some (.symbol (.word ("template:"++k)),s.drop code.length)
  else none

def atom (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '>', '='::t => some (.symbol (.word ">="),t)
  | '<','!'::_ => none
  | '<',t => some (.symbol (.word "<"),t)
  | '`',t => matchesAt t "length" <|> matchesAt t "type" <|> matchesAt t "value"
  | _,_ => PromiseMethod.extra line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,c::cs => do
    let (piece,more) ← atom line c cs
    let tail ← scan n piece.after more
    return piece.emit line tail
end Read

def lexAll (body : String) : Result Tokens :=
  let text := bytes body
  match Read.scan (text.length+1) false text with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Intl.ListFormat token"
end JsProof.Test262.IntlListRender
