import Test262ComputedFunction
import Test262ComputedRadix
import Test262Identifier

/-!
An ASCII token grammar except for quoted text. Whitespace retains the
line-terminator condition for return and arrow bodies. Comments belong
only to the common checked header. Operators have maximal spellings.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.WithComputed
open Values Objects

inductive Kind where
  | escaped (s : String) | functionKey (source : SourceFunction)
  | word (s : String) | natural (n : Nat) | text (s : Text)
  | lb | rb | lp | rp | lc | rc | semi | comma | dot | colon | question | arrow
  | binary (op : Binary) | update (op : Binary) | assign
  | logic (op : Logic) (assigning : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Token where
  kind : Kind
  line : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Tokens := List Token

private def nameChars (acc : List Char) : List Char → String × List Char
  | [] => (String.ofList acc.reverse,[])
  | c :: cs =>
    if idPart c then nameChars (c :: acc) cs else (String.ofList acc.reverse,c :: cs)

-- A separator must have a decimal digit on either side.
private def moreDigits (n : Nat) : List Char → Option (Nat × List Char)
  | [] => some (n,[])
  | '_' :: d :: rest => do
    guard (digit d)
    let next := 10 * n + (d.toNat - 48)
    guard (next ≤ limit)
    moreDigits next rest
  | c :: cs => do
    if !digit c then return (n,c :: cs)
    let next := 10 * n + (c.toNat - 48)
    guard (next ≤ limit)
    moreDigits next cs

private def positiveScale (n : Nat) : List Char → Option (Nat × List Char)
  | d :: cs => do
    guard (digit d)
    let next := n * (10 ^ (d.toNat - 48))
    guard (next ≤ limit)
    return (next,cs)
  | [] => none

private def scaled (n : Nat) : List Char → Option (Nat × List Char)
  | '.' :: 'e' :: '+' :: cs | '.' :: 'E' :: '+' :: cs
  | 'e' :: '+' :: cs | 'E' :: '+' :: cs => positiveScale n cs
  | '.' :: 'e' :: cs | '.' :: 'E' :: cs | 'e' :: cs | 'E' :: cs => positiveScale n cs
  | cs => some (n,cs)

private def number (c : Char) (cs : List Char) : Option (Kind × List Char) := do
  let (value,rest) ← match c,cs with
    | '0',d :: tail => do
      if let some radix := Radix.base d then Radix.scan radix tail
      else do
        guard (!digit d && d != '_')
        scaled 0 cs
    | _,_ => do
      let (n,tail) ← moreDigits (c.toNat - 48) cs
      scaled n tail
  guard (!rest.head?.any (fun x => idPart x || x == '.' || x == '\\' || x.toNat ≥ 128))
  return (.natural value,rest)

private def punct : Char → Option Kind
  | '[' => some .lb
  | ']' => some .rb
  | '(' => some .lp
  | ')' => some .rp
  | '{' => some .lc
  | '}' => some .rc
  | ';' => some .semi
  | ',' => some .comma
  | '.' => some .dot
  | ':' => some .colon
  | '?' => some .question
  | '=' => some .assign
  | '+' => some (.binary .add)
  | '-' => some (.binary .subtract)
  | '*' => some (.binary .multiply)
  | '/' => some (.binary .divide)
  | '|' => some (.binary .bitOr)
  | _ => none

private def propertyName (c : Char) (cs : List Char) : Option (Kind × List Char) := do
  let (name,true,rest) ← Identifier.read c cs | none
  return (.escaped name,rest)

private def plain (c : Char) (cs : List Char) : Option (Kind × List Char) :=
  match c,cs with
  | '\'', _ | '"', _ => do
    let (units,rest) ← Text.quoted c cs
    return (.text units,rest)
  | '/', '/' :: _ | '/', '*' :: _ | '+', '+' :: _ | '-', '-' :: _
  | '=', '=' :: _ | '*', '*' :: _ | '?', '.' :: _ => none
  | '=', '>' :: tail => some (.arrow,tail)
  | '|', '|' :: '=' :: tail => some (.logic .or true,tail)
  | '&', '&' :: '=' :: tail => some (.logic .and true,tail)
  | '?', '?' :: '=' :: tail => some (.logic .nullish true,tail)
  | '|', '|' :: tail => some (.logic .or false,tail)
  | '&', '&' :: tail => some (.logic .and false,tail)
  | '?', '?' :: tail => some (.logic .nullish false,tail)
  | '|', '=' :: tail => some (.update .bitOr,tail)
  | '+', '=' :: tail => some (.update .add,tail)
  | '-', '=' :: tail => some (.update .subtract,tail)
  | '*', '=' :: tail => some (.update .multiply,tail)
  | '/', '=' :: tail => some (.update .divide,tail)
  | _, _ => do
    if digit c then return ← number c cs
    if c = '\\' then return ← propertyName c cs
    if idStart c then
      let (s,rest) := nameChars [c] cs
      if rest.head? = some '\\' then return ← propertyName c cs
      return (.word s,rest)
    return (← punct c,cs)

private def unmodified (form : Form) (cs : List Char) : Option (Kind × List Char) := do
  let (source,rest) ← FunctionSource.capture form cs
  return (.functionKey source,rest)

private def next (c : Char) (cs : List Char) : Option (Kind × List Char) :=
  match c,cs with
  | '(',_ => unmodified .arrow (c :: cs) <|> plain c cs
  | 'f','u' :: _ => unmodified .ordinary (c :: cs) <|> plain c cs
  | _,_ => plain c cs

private def scan (line : Bool) (rev : Tokens) : Nat → List Char → Result Tokens
  | _, [] => .ok rev.reverse
  | 0, _ => reject "parser-limit" "computed property token limit"
  | n+1, c :: cs => do
    if whitespace c then scan (line || c == '\r' || c == '\n') rev n cs
    else
      let some (k,rest) := next c cs | reject "unsupported-token" "computed property token"
      scan false (⟨k,line⟩ :: rev) n rest

def lexAll (body : String) : Result Tokens := scan false [] body.utf8ByteSize (bytes body)

end JsProof.Test262.Classes.WithComputed
