import Test262RuntimeLex
import Test262Decimal

/-!
An isolated extension to the Runtime scanner. A loose equality token is
indivisible. Integer, fractional and decimal BigInt lexemes cannot consume
part of an identifier. Internal markers are invalid binding identifiers.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectBox
open Values
abbrev Tokens := Runtime.Tokens

namespace Scanner
open JsProof.Test262.Runtime (Lexeme)

def digits : List Char → List Char × List Char
  | [] => ([],[])
  | c::cs => if digit c then
      let (more,tail) := digits cs
      (c::more,tail)
    else ([],c::cs)

def magnitude (before : Nat) (cs : List Char) :=
  cs.foldl (fun n c => n*10 + (c.toNat - 48)) before

def numeric (c : Char) (cs : List Char) : Option (List Lexeme × List Char) := do
  let (whole,tail) := digits cs
  guard (whole.length < 20 && (c != '0' || whole.isEmpty))
  let n := magnitude (c.toNat - 48) whole
  match tail with
  | 'n'::more =>
    guard (!more.head?.any idPart)
    return ([.word "#big",.number n],more)
  | '.'::more =>
    let (digits,rest) := digits more
    guard (!digits.isEmpty && digits.length + whole.length < 20 && !rest.head?.any idPart)
    return ([.tenths (magnitude n digits) digits.length],rest)
  | _ =>
    guard (!tail.head?.any idPart && n ≤ 9007199254740991)
    return ([.number n],tail)

def emit (line : Bool) : List Lexeme → Tokens → Tokens
  | [],ts => ts
  | x::xs,ts => ⟨x,line⟩ :: emit false xs ts

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c::cs => do
    if digit c then
      let (tokens,tail) ← numeric c cs
      return emit line tokens (← scan fuel false tail)
    if let ('=','='::tail) := (c,cs) then
      if tail.head? != some '=' then
        return ⟨.word "==",line⟩ :: (← scan fuel false tail)
    let (p,tail) ← Runtime.Lex.read false line c cs
    let more ← scan fuel p.after tail
    return p.emit line more

theorem markers : identifier "#big" = false ∧ identifier "==" = false := ⟨rfl,rfl⟩
end Scanner

def lexAll (s : String) : Result Tokens :=
  match Scanner.scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported wrapper expression"
  | some ts => .ok ts
end JsProof.Test262.ObjectBox
