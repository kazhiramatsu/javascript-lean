import Test262ClassElementsLex

/-!
Identifier names and string literals use the shared readers. The supported
operators are limited to the punctuation of class fields and assertions.
Source positions retain line breaks for each restricted production.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fields
open Values Objects

inductive Kind where
  | word (s : String) | escaped (s : String)
  | natural (n : Nat) | text (s : Text)
  | lb | rb | lc | rc | lp | rp | comma | semi | dot | assign | star | bang | colon
  deriving Repr, DecidableEq, Lean.ToExpr

structure Token where
  kind : Kind
  line : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Tokens := List Token

private def punctuation : Char → Option Kind
  | '[' => some .lb
  | ']' => some .rb
  | '{' => some .lc
  | '}' => some .rc
  | '(' => some .lp
  | ')' => some .rp
  | ',' => some .comma
  | ';' => some .semi
  | '.' => some .dot
  | '=' => some .assign
  | '*' => some .star
  | '!' => some .bang
  | ':' => some .colon
  | _ => none

private def digits (n : Nat) : List Char → Nat × List Char
  | [] => (n,[])
  | c :: cs => if digit c then digits (n*10+(c.toNat-48)) cs else (n,c :: cs)

private def one (c : Char) (cs : List Char) : Option (Kind × List Char) := do
  if c = '"' ∨ c = '\'' then
    let (s,rest) ← Text.quoted c cs
    return (.text s,rest)
  if digit c then
    if c = '0' then guard (!cs.head?.any digit)
    let (value,rest) := digits (c.toNat-48) cs
    guard (value ≤ 9007199254740991)
    guard (!rest.head?.any (fun x => idPart x || x == '.' || x == '\\' || x.toNat ≥ 128))
    return (.natural value,rest)
  if let some k := punctuation c then return (k,cs)
  let (name,escaped,rest) ← Identifier.read c cs
  return (if escaped then .escaped name else .word name,rest)

private def lineComment : List Char → Option (List Char)
  | [] => some []
  | c :: cs =>
    if Elements.lineEnd c then some (c :: cs)
    else if c.toNat < 128 then lineComment cs else none

private def scan (line : Bool) (rev : Tokens) : Nat → List Char → Result Tokens
  | _, [] => .ok rev.reverse
  | 0, _ => reject "parser-limit" "field token limit"
  | n+1, '/' :: '*' :: cs => do
    let some (changed,rest) := Elements.block cs | reject "unsupported-comment" "block"
    scan (line || changed) rev n rest
  | n+1, '/' :: '/' :: cs => do
    let some rest := lineComment cs | reject "unsupported-comment" "line"
    scan line rev n rest
  | n+1, c :: cs => do
    if whitespace c then scan (line || Elements.lineEnd c) rev n cs
    else
      let some (k,rest) := one c cs | reject "unsupported-token" "field"
      scan false (⟨k,line⟩ :: rev) n rest

def lexAll (body : String) : Result Tokens := scan false [] body.utf8ByteSize (bytes body)

abbrev Read (α : Type) := Tokens → Option (α × Tokens)

def eat (k : Kind) : Tokens → Option Tokens
  | ⟨q,_⟩ :: tail => if k = q then some tail else none
  | [] => none

def word : Read String
  | ⟨.word s,_⟩ :: rest => some (s,rest)
  | _ => none

def identName : Read String
  | ⟨.word s,_⟩ :: rest | ⟨.escaped s,_⟩ :: rest => some (s,rest)
  | _ => none

theorem no_escaped_keyword (kw n : String) (line : Bool) (rest : Tokens) :
    eat (.word kw) (⟨.escaped n,line⟩ :: rest) = none := rfl
end JsProof.Test262.Classes.Fields
