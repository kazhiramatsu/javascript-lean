import ObjectModel
import Test262DefaultsSyntax
import Test262GlobalNames
import Test262WriteSyntax

/-!
Line-sensitive lexer for synchronous generator Scripts. In particular
a line break inside a block comment separates yield from its operand.
Question mark and a restricted loop comparison are additional tokens.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMethod
open Values Objects

abbrev Modes := Destructuring.Write.Modes

inductive Kind where
  | word (s : String)
  | number (n : Nat)
  | str (s : Text)
  | lp | rp | lb | rb | lc | rc | dot | colon | semi | comma
  | eq | plus | increment | minus | star | question | less
  deriving Repr, Lean.ToExpr, DecidableEq

structure Token where
  kind : Kind
  line : Bool
  deriving Repr, Lean.ToExpr, DecidableEq

abbrev Tokens := List Token
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def kind : Runtime.Lexeme → Option Kind
  | .word x => some (.word x)
  | .str s => some (.str s)
  | .number n => some (.number n)
  | .lp => some .lp
  | .rp => some .rp
  | .lb => some .lb
  | .rb => some .rb
  | .lc => some .lc
  | .rc => some .rc
  | .colon => some .colon
  | .semi => some .semi
  | .dot => some .dot
  | .comma => some .comma
  | .eq => some .eq
  | .plus => some .plus
  | .increment => some .increment
  | .minus => some .minus
  | .star => some .star
  | _ => none

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'?'::rest => do
    guard (!rest.head?.any (fun c => c == '?' || c == '.'))
    return ⟨.question,line⟩ :: (← scan fuel false rest)
  | fuel+1,line,'<'::rest => do
    guard (!rest.head?.any (fun c => c == '<' || c == '=' || c == '!'))
    return ⟨.less,line⟩ :: (← scan fuel false rest)
  | fuel+1,line,c::cs => do
    let (item,rest) ← Runtime.Lex.read false line c cs
    match item with
    | .space after => scan fuel after rest
    | .symbol t =>
      let tag ← kind t
      return ⟨tag,line⟩ :: (← scan fuel false rest)

def lexAll (body : String) : Result Tokens :=
  match scan (body.utf8ByteSize+1) false (bytes body) with
  | some tokens => .ok tokens
  | none => reject "syntax" "unsupported generator token"

theorem allowed {p : Prop} [Decidable p] {u : Unit} (ok : guard p = some u) : p := by
  by_cases yes : p
  · exact yes
  · simp only [guard,yes] at ok; cases ok

def units (s : String) : Text := (bytes s).map Char.toNat

namespace Read
def take : List Kind → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if k = t.kind then take ks ts else none

def name : Reader String
  | ⟨.word x,_⟩::ts => if Realm.scriptIdentifier x then some (x,ts) else none
  | _ => none

def genName : Reader String
  | ⟨.word "yield",_⟩::ts => some ("yield",ts)
  | ts => name ts

def num : Reader Nat
  | ⟨.number n,_⟩::ts => some (n,ts)
  | _ => none

def scalar : Reader Datum
  | ⟨.str x,_⟩::ts => some (.text x,ts)
  | ⟨.word "null",_⟩::ts => some (.null,ts)
  | ⟨.word "undefined",_⟩::ts => some (.undef,ts)
  | ⟨.word "true",_⟩::ts => some (.flag true,ts)
  | ⟨.word "false",_⟩::ts => some (.flag false,ts)
  | ⟨.number n,_⟩::ts => some (.number (.ofNat n),ts)
  | ⟨.minus,_⟩::⟨.number n,_⟩::ts => some (.number (Number.ofNat n).negate,ts)
  | _ => none

def returnLine (ts : Tokens) := ts.head?.any Token.line

def endStmt (ts : Tokens) : Option Tokens := do
  if let some rest := take [.semi] ts then return rest
  if let ⟨.rc,_⟩::_ := ts then return ts
  guard ts.isEmpty
  return ts
end Read
end JsProof.Test262.GeneratorMethod
