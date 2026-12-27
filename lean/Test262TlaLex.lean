import Test262Source

/-!
Module tokens for the top-level await evaluator. Only expression-start
positions admit a regexp. The grammar admits no division operators,
regexp flags, template substitutions or automatic semicolon insertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleAwait
open Values

inductive Token where
  | sym (s : String)
  | text (s : Text)
  | number (n : Nat)
  | regexp (digit : Char)
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Tokens := List Token

namespace Scanner

private def digits (acc : Nat) : List Char → Nat × List Char
  | [] => (acc,[])
  | c :: cs => if digit c then digits (10 * acc + (c.toNat - 48)) cs else (acc,c::cs)

private def name (rev : List Char) : List Char → String × List Char
  | [] => (String.ofList rev.reverse,[])
  | c :: cs => if idPart c then name (c::rev) cs else (String.ofList rev.reverse,c::cs)

private def one (c : Char) (cs : List Char) : Option (Token × List Char) := do
  if idStart c then
    let (key,tail) := name [c] cs
    return (.sym key,tail)
  if digit c then
    guard (c != '0' || !cs.head?.any digit)
    let (n,tail) := digits (c.toNat - 48) cs
    guard (n ≤ 9007199254740991)
    guard (!tail.head?.any (fun x => idPart x || x == '.'))
    return (.number n,tail)
  if c == '"' || c == '\'' then
    let (s,tail) ← Text.quoted c cs
    return (.text s,tail)
  if c == '`' then
    let '`' :: tail := cs | none
    return (.text [],tail)
  if c == '/' then
    let d :: '/' :: tail := cs | none
    guard (digit d && !tail.head?.any idPart)
    return (.regexp d,tail)
  guard (['(',')','{','}','[',']',';',',','=', '.', ':'].contains c)
  return (.sym (String.singleton c),cs)

-- These are bytes. Do not consume a Unicode line terminator as comment
-- text. The non-ASCII symbol in the generated grammar comments is U+2260.
private def line : List Char → Option (List Char)
  | [] => some []
  | c :: cs =>
    if c = '\n' ∨ c = '\r' then some (c::cs)
    else if c.toNat = 0xe2 then do
      let a :: b :: rest := cs | none
      guard (a.toNat == 0x89 && b.toNat == 0xa0)
      line rest
    else line cs

private def scan (restricted : Bool) (rev : Tokens) : Nat → List Char → Result Tokens
  | _, [] => .ok rev.reverse
  | 0, _ => reject "parser-limit" "module token limit"
  | n+1, '/' :: '/' :: rest => do
    let some tail := line rest | reject "unsupported-token" "module line comment"
    scan restricted rev n tail
  | n+1, c :: cs => do
    if whitespace c then
      if restricted && (c == '\r' || c == '\n') then
        reject "unsupported-token" "line terminator after return or throw"
      else scan restricted rev n cs
    else
      let some (t,tail) := one c cs | reject "unsupported-token" "module expression"
      let restricted := match t with
        | .sym "return" | .sym "throw" => true
        | _ => false
      scan restricted (t::rev) n tail

def tokenize (body : String) := scan false [] body.utf8ByteSize (bytes body)

end Scanner

abbrev lexAll := Scanner.tokenize

end JsProof.Test262.ModuleAwait
