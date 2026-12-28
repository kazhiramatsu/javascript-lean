import Test262RuntimeLex

/-! Reuse the Script scanner for trivia, quoted strings, punctuation
and identifiers. The additional decimal grammar retains all digits:
neither a host float nor a safe-integer conversion precedes RoundMVResult.
Reject a line terminator after return, including through block trivia. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.KeyOperand
open Values (Text)

inductive K where
  | word (name : String)
  | number (c places : Nat)
  | str (s : Text)
  | lp | rp | lb | rb | lc | rc | dot | colon | semi | comma
  | eq | minus | different
  deriving Repr, Lean.ToExpr

abbrev Tokens := List K
abbrev Reader (A : Type) := Tokens → Option (A × Tokens)

def simple : Runtime.Lexeme → Option K
  | .word w => some (.word w)
  | .str s => some (.str s)
  | .lp => some .lp
  | .rp => some .rp
  | .lb => some .lb
  | .rb => some .rb
  | .lc => some .lc
  | .rc => some .rc
  | .dot => some .dot
  | .colon => some .colon
  | .comma => some .comma
  | .semi => some .semi
  | .eq => some .eq
  | .minus => some .minus
  | _ => none

def takeDigits (c n : Nat) : List Char → Nat × Nat × List Char
  | [] => (c,n,[])
  | d::ds =>
    if digit d then takeDigits (10*c + (d.toNat - 48)) (n+1) ds
    else (c,n,d::ds)

def decimalToken (first : Char) (cs : List Char) : Option (K × List Char) := do
  let (v,n,rest) := takeDigits (first.toNat - 48) 1 cs
  guard (n ≤ 64 && (first != '0' || n == 1))
  match rest with
  | '.' :: more =>
    let (c,p,t) := takeDigits v 0 more
    guard (0 < p && p+n ≤ 64 && !t.head?.any idStart)
    return (.number c p, t)
  | _ =>
    guard (!rest.head?.any idStart)
    return (.number v 0,rest)

def scan : Nat → Bool → Bool → List Char → Option Tokens
  | 0,_,_,_ => none
  | _+1,_,_,[] => some []
  | n+1,_,_,'!' :: '=' :: '=' :: cs => do
    return .different :: (← scan n false false cs)
  | n+1,line,restricted,c::cs => do
    if digit c then
      let (tok,t) ← decimalToken c cs
      return tok :: (← scan n false false t)
    let (part,t) ← Runtime.Lex.read false line c cs
    match part with
    | .space newline =>
      guard (!(restricted && newline))
      scan n newline restricted t
    | .symbol raw =>
      let tok ← simple raw
      let checkLine := match tok with | .word "return" => true | _ => false
      return tok :: (← scan n false checkLine t)

def lexAll (body : String) : Result Tokens := do
  let cs := bytes body
  let some ts := scan (cs.length + 1) true false cs
    | reject "syntax" "unsupported property operand"
  return ts

theorem scanned {body : String} {ts : Tokens} (lex : lexAll body = .ok ts) :
    scan ((bytes body).length + 1) true false (bytes body) = some ts := by
  dsimp only [lexAll] at lex
  cases r : scan ((bytes body).length + 1) true false (bytes body) with
  | none => rw [r] at lex; cases lex
  | some a => rw [r] at lex; cases lex; rfl

end JsProof.Test262.KeyOperand
