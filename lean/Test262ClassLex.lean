import Test262Source

/- Closed lexer for ordinary class examples. The admitted Unicode
   identifiers exercise the source spellings in the class-elements tests.
   Private names require an immediately adjacent IdentifierName. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes
open Values

inductive Kind where
  | word (name : String)
  | hidden (name : String)
  | natural (value : Nat)
  | text (s : Text)
  | lp | rp | lc | rc | semi | comma | dot | bang | assign | times | divide | colon
  deriving Repr, DecidableEq, Lean.ToExpr

structure Token where
  kind : Kind
  line : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Tokens := List Token

private def punctuation : Char → Option Kind
  | '(' => some .lp
  | ')' => some .rp
  | '{' => some .lc
  | '}' => some .rc
  | ';' => some .semi
  | ',' => some .comma
  | '.' => some .dot
  | '!' => some .bang
  | '=' => some .assign
  | '*' => some .times
  | '/' => some .divide
  | ':' => some .colon
  | _ => none

-- U+2118 is an Other_ID_Start. U+200C and U+200D are permitted only
-- as identifier continuations. Decode them before comparing names.
private def letter (first : Bool) : List Char → Option (Char × Bool × List Char)
  | '\\' :: 'u' :: '{' :: '6' :: 'F' :: '}' :: rest => some ('o',true,rest)
  | '\\' :: 'u' :: '2' :: '1' :: '1' :: '8' :: rest => some (Char.ofNat 0x2118,false,rest)
  | '\\' :: 'u' :: '2' :: '0' :: '0' :: 'C' :: rest =>
    if first then none else some (Char.ofNat 0x200c,false,rest)
  | '\\' :: 'u' :: '2' :: '0' :: '0' :: 'D' :: rest =>
    if first then none else some (Char.ofNat 0x200d,false,rest)
  | a :: b :: c :: rest =>
    if a.toNat = 0xe2 && b.toNat = 0x84 && c.toNat = 0x98 then
      some (Char.ofNat 0x2118,false,rest)
    else if !first && a.toNat = 0xe2 && b.toNat = 0x80 && c.toNat = 0x8c then
      some (Char.ofNat 0x200c,false,rest)
    else if !first && a.toNat = 0xe2 && b.toNat = 0x80 && c.toNat = 0x8d then
      some (Char.ofNat 0x200d,false,rest)
    else if (if first then idStart a else idPart a) then some (a,false,b::c::rest)
    else none
  | a :: rest =>
    if (if first then idStart a else idPart a) then some (a,false,rest) else none
  | [] => none

private def nameRun (rev : List Char) (escaped : Bool) :
    Nat → List Char → Option (String × List Char)
  | 0, _ => none
  | n+1, input => do
    match letter rev.isEmpty input with
    | some (c,special,rest) => nameRun (c::rev) (escaped || special) n rest
    | none =>
      guard (!rev.isEmpty)
      let name := String.ofList rev.reverse
      -- Do not convert an escaped spelling into a reserved-word token.
      guard (!escaped || name == "o" || name == "o_")
      return (name,input)

private def digits (value : Nat) : List Char → Nat × List Char
  | [] => (value,[])
  | c :: cs =>
    if digit c then digits (value * 10 + (c.toNat - 48)) cs else (value,c::cs)

private def numeral (c : Char) (cs : List Char) : Option (Kind × List Char) := do
  if c = '0' then guard (!cs.head?.any digit)
  let (value,rest) := digits (c.toNat - 48) cs
  guard (value ≤ 9007199254740991)
  guard (!(rest.head?.any (fun x => idPart x || x == '.' || x == '\\' || x.toNat ≥ 128)))
  return (.natural value,rest)

private def one (fuel : Nat) (c : Char) (cs : List Char) : Option (Kind × List Char) := do
  if c = '\'' ∨ c = '"' then
    let (units,rest) ← Text.quoted c cs
    return (.text units,rest)
  if digit c then return ← numeral c cs
  if let some k := punctuation c then return (k,cs)
  if c = '#' then
    let (name,rest) ← nameRun [] false (fuel+2) cs
    return (.hidden name,rest)
  let (name,rest) ← nameRun [] false (fuel+2) (c::cs)
  return (.word name,rest)

-- A line comment cannot swallow U+2028 or U+2029. In this grammar every
-- byte with leading value E2 in a line comment is unsupported.
private def skipLine : List Char → Option (List Char)
  | [] => some []
  | c :: cs =>
    if c = '\r' ∨ c = '\n' then some (c::cs)
    else if c.toNat = 0xe2 then none else skipLine cs

private def scan (line : Bool) (acc : Tokens) : Nat → List Char → Result Tokens
  | _, [] => .ok acc.reverse
  | 0, _ => reject "parser-limit" "class token limit"
  | n+1, '/' :: '/' :: rest => do
    let some next := skipLine rest | reject "unsupported-token" "line comment outside the grammar"
    scan line acc n next
  | n+1, c :: cs => do
    if whitespace c then
      scan (line || c == '\r' || c == '\n') acc n cs
    else
      let some (kind,rest) := one n c cs | reject "unsupported-token" "class token outside the grammar"
      scan false (⟨kind,line⟩::acc) n rest

def lexAll (body : String) : Result Tokens := scan false [] body.utf8ByteSize (bytes body)

end JsProof.Test262.Classes
