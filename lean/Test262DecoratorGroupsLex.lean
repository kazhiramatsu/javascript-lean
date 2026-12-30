import Test262NumeralLex

/-!
Proposal-decorators as specified by tc39/ecma262#2417 at 59003ed6.
The nonstandard @ marker and private names are distinct word tokens that
cannot arise as public identifiers. Do not strip trivia after a # sign.
Use the existing restricted Script scanner for trivia and punctuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DecoratorGroups
open JsProof.Test262.Runtime (Tokens Token Lexeme)

namespace Scanner
open JsProof.Test262.Runtime (Input)
open JsProof.Test262.Runtime.Lex (Part)

/-- All identifier escapes admitted here denote BMP code points.
    The two format controls are allowed only between identifier parts. -/
def identifier : Input → Option (String × Input)
  | '\\' :: 'u' :: '{' :: '6' :: 'F' :: '}' :: tail => some ("o", tail)
  | '\\' :: 'u' :: '2' :: '1' :: '1' :: '8' :: tail => some ("℘", tail)
  | 'Z' :: 'W' :: '_' :: '\\' :: 'u' :: '2' :: '0' :: '0' :: 'C' :: '_' :: 'N' :: 'J' :: tail =>
    some ("ZW_\u200c_NJ", tail)
  | 'Z' :: 'W' :: '_' :: '\\' :: 'u' :: '2' :: '0' :: '0' :: 'D' :: '_' :: 'J' :: tail =>
    some ("ZW_\u200d_J", tail)
  | c :: cs => do
    guard (idStart c)
    let (.symbol (.word s),tail) ← Runtime.Lex.read false false c cs | none
    some (s,tail)
  | [] => none

def boundary : Input → Bool
  | [] => true
  | c :: _ => !(idPart c || c == '\\')

def word (priv : Bool) (cs : Input) : Option (Part × Input) := do
  let (s,tail) ← identifier cs
  guard (boundary tail)
  some (.symbol (.word (if priv then "#" ++ s else s)),tail)

def read (line : Bool) (c : Char) (cs : Input) : Option (Part × Input) :=
  if c == '@' then some (.symbol (.word "@"), cs)
  else if c == '#' then word true cs
  else if idStart c || c == '\\' then word false (c::cs)
  else Runtime.Lex.read false line c cs

abbrev Scanned := Numeral.Scanner.Stream.Scanned read

theorem adjacent {priv cs part d rest} (ok : word priv cs = some (part,d::rest)) :
    boundary (d::rest) = true := by
  unfold word at ok
  cases h : identifier cs with
  | none => rw [h] at ok; cases ok
  | some pair =>
    obtain ⟨s,tail⟩ := pair
    rw [h] at ok
    change (do
      guard (boundary tail)
      some (Part.symbol (.word (if priv then "#" ++ s else s)),tail)) = _ at ok
    cases b : boundary tail with
    | false => rw [b] at ok; cases ok
    | true => rw [b] at ok; cases ok; exact b

end Scanner

def lex (s : String) : Result Tokens :=
  match Numeral.Scanner.Stream.scan Scanner.read (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported decorator spelling"

theorem lexed_body {s : String} {ts : Tokens} (ok : lex s = .ok ts) :
    Scanner.Scanned false (bytes s) ts := by
  unfold lex at ok
  split at ok
  next h => cases ok; exact Numeral.Scanner.Stream.sound h
  next => cases ok

end JsProof.Test262.DecoratorGroups
