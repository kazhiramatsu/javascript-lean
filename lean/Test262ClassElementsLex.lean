import Test262ClassElementsSyntax
import Test262Identifier

/-!
Records line terminators before each token, including a CR or LF in
a multiline comment. Accepted comments contain only ASCII bytes.
U+2028 and U+2029 are never silently treated as ordinary trivia.
Escaped IdentifierNames remain distinct from keyword tokens.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Elements
open Values Objects

inductive Kind where
  | word (s : String) | escaped (s : String) | hidden (name : String)
  | natural (n : Nat) | text (s : Text)
  | lb | rb | lc | rc | lp | rp | comma | semi | dot | assign | star
  deriving Repr, DecidableEq, Lean.ToExpr

structure Token where
  kind : Kind
  line : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Tokens := List Token

def lineEnd (c : Char) : Bool := c == '\n' || c == '\r'

def block : List Char → Option (Bool × List Char)
  | [] => none
  | c :: cs =>
    if c = '*' ∧ cs.head? = some '/' then some (false,cs.drop 1)
    else if c.toNat < 128 then do
      let (line,tail) ← block cs
      return (lineEnd c || line,tail)
    else none

theorem block_source {xs line rest} (ok : block xs = some (line,rest)) :
    ∃ inside, xs = inside ++ '*' :: '/' :: rest ∧ inside.any lineEnd = line := by
  induction xs generalizing line with
  | nil => cases ok
  | cons c cs ih =>
    rw [block] at ok
    split at ok
    · rename_i hit
      obtain ⟨rfl,next⟩ := hit
      cases cs with
      | nil => cases next
      | cons d ds =>
        cases next
        cases ok
        exact ⟨[],rfl,rfl⟩
    split at ok
    · cases tail : block cs with
      | none => rw [tail] at ok; cases ok
      | some pair =>
        obtain ⟨has,more⟩ := pair
        rw [tail] at ok
        cases ok
        obtain ⟨used,eq,lf⟩ := ih tail
        refine ⟨c :: used,congrArg (List.cons c) eq,?_⟩
        rw [List.any_cons,lf]
    · cases ok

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
  if c = '#' then
    let first :: tail := cs | none
    let (name,_,rest) ← Identifier.read first tail
    return (.hidden name,rest)
  let (name,escaped,rest) ← Identifier.read c cs
  return (if escaped then .escaped name else .word name,rest)

private def scan (line : Bool) (rev : Tokens) : Nat → List Char → Result Tokens
  | _, [] => .ok rev.reverse
  | 0, _ => reject "parser-limit" "class element token limit"
  | n+1, '/' :: '*' :: cs => do
    let some (changed,rest) := block cs | reject "unsupported-comment" "class comment"
    scan (line || changed) rev n rest
  | n+1, c :: cs => do
    if whitespace c then scan (line || lineEnd c) rev n cs
    else
      let some (k,rest) := one c cs | reject "unsupported-token" "class element"
      scan false (⟨k,line⟩ :: rev) n rest

def lexAll (body : String) : Result Tokens := scan false [] body.utf8ByteSize (bytes body)

end JsProof.Test262.Classes.Elements
