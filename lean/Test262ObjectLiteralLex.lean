import ObjectModel
import Test262RuntimeLex
import Test262DefaultsSyntax
import Test262GlobalNames

/-!
Reuse the line-aware Script lexer. A contiguous !== is recognized
as a separate token. Neither isolated ! nor === is interchangeable
with this operator. The eval reader operates on decoded UTF-16 units.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLiteral
open Values Objects

inductive Kind where
  | word (name : String)
  | str (units : Text)
  | number (n : Nat)
  | lp | rp | lc | rc | lb | rb | colon | semi | dot | comma
  | eq | plus | minus | different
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
  | .minus => some .minus
  | _ => none

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'!'::'='::'='::rest => do
    return ⟨.different,line⟩ :: (← scan fuel false rest)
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
  | none => reject "syntax" "unsupported literal token"

def decoded (source : Text) := source.map Char.ofNat

def innerLex (source : Text) : Option Tokens := do
  guard (source.all (fun n => n < 128))
  guard ((decoded source).map Char.toNat = source)
  scan (source.length+1) false (decoded source)

theorem allowed {p : Prop} [Decidable p] {u : Unit} (ok : guard p = some u) : p := by
  by_cases yes : p
  · exact yes
  · simp only [guard,yes] at ok; cases ok

theorem inner_exact {source ts} (ok : innerLex source = some ts) :
    source.all (fun n => n < 128) = true ∧ (decoded source).map Char.toNat = source ∧
      scan (source.length+1) false (decoded source) = some ts := by
  rw [innerLex] at ok
  obtain ⟨_,ascii,ok⟩ := Defaults.splitBind ok
  obtain ⟨_,units,ok⟩ := Defaults.splitBind ok
  exact ⟨allowed ascii,allowed units,ok⟩

def unitCodes (s : String) : Text := (bytes s).map Char.toNat
def protoKey := unitCodes "__proto__"

def bindingName (x : String) : Bool := Realm.scriptIdentifier x || x == "__proto__"
end JsProof.Test262.ObjectLiteral
