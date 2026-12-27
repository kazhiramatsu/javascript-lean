import Test262NumberFormatCoerce
import Test262DataViewNumericScan

/-!
A typed call records whether the method came through a prototype, a
detached alias or the receiver. Captured input variables have fixed
non-shadowing roles. Class N is available only in the derived case.
The lexer retains all decimal coefficients and restricted punctuation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NumberFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)

inductive Route where
  | direct | through | detached
  deriving Repr, Lean.ToExpr

structure Request where
  method : Method
  route : Route
  self : Input
  arg : Input
  deriving Repr, Lean.ToExpr

inductive Check where
  | text (s : Text)
  | stringOf (x : Number)
  | typeOf (s : Text)
  | raises (e : Fault)
  | caught
  deriving Repr, Lean.ToExpr

inductive Command where
  | init (x : String) (item : Input)
  | derived (x : Number)
  | alias (method : Method)
  | reset
  | test (req : Request) (check : Check)
  | count (x : Number)
  | ownLength (present : Bool)
  | length (n : Number)
  deriving Repr, Lean.ToExpr

def Command.observes : Command → Bool
  | .test .. | .count .. | .ownLength .. | .length .. => true
  | _ => false

structure Program where
  derived : Bool
  commands : List Command
  deriving Repr, Lean.ToExpr

abbrev Tokens := Lex.Tokens

def lexAll (s : String) : Result Tokens :=
  match DataViewNumericScan.first s with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported decimal method token"

namespace Read

inductive Atom where
  | lp | rp | lb | rb | lc | rc | dot | semi | comma | colon | eq | next | arrow
  | plus | minus | word (name : String) | str (s : Text)
  | decimal (n : Nat) | fraction (c : Nat) (e : Int) | bigint (n : Int)
  deriving DecidableEq

def narrow : Lex.Kind → Option Atom
  | .lp => some .lp
  | .rp => some .rp
  | .lb => some .lb
  | .rb => some .rb
  | .lc => some .lc
  | .rc => some .rc
  | .dot => some .dot
  | .semi => some .semi
  | .comma => some .comma
  | .colon => some .colon
  | .gt => some .eq
  | .question => some .next
  | .word "=>" => some .arrow
  | .sign false => some .plus
  | .sign true => some .minus
  | .word x => some (.word x)
  | .text s => some (.str s)
  | .decimal n => some (.decimal n)
  | .fraction c e => some (.fraction c e)
  | .bigint n => some (.bigint n)
  | _ => none

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def take : List Atom → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if narrow t.kind = some k then take ks ts else none

def word : Reader String
  | ⟨.word x,_,_⟩::ts => some (x,ts)
  | _ => none

def text : Reader Text
  | ⟨.text s,_,_⟩::ts => some (s,ts)
  | _ => none

def method : Reader Method
  | ⟨.word "toFixed",_,_⟩::ts => some (.toFixed,ts)
  | ⟨.word "toExponential",_,_⟩::ts => some (.toExponential,ts)
  | ⟨.word "toPrecision",_,_⟩::ts => some (.toPrecision,ts)
  | ⟨.word "toString",_,_⟩::ts => some (.toString,ts)
  | _ => none

def fault : Reader Fault
  | ⟨.word "TypeError",_,_⟩::ts => some (.typeError,ts)
  | ⟨.word "RangeError",_,_⟩::ts => some (.rangeError,ts)
  | ⟨.word "Test262Error",_,_⟩::ts => some (.testError,ts)
  | _ => none

def unsigned : Reader Number
  | ⟨.decimal n,_,_⟩::ts => if n < 10^20 then some (.ofNat n,ts) else none
  | ⟨.fraction c e,_,_⟩::ts => do return (← Decimal.ofParts false c e,ts)
  | ⟨.word "NaN",_,_⟩::ts => some (.nan,ts)
  | ⟨.word "Infinity",_,_⟩::ts => some (.posInfinity,ts)
  | t => do
    let (name,t) ← word (← take [.word "Number",.dot] t)
    match name with
    | "NaN" => return (.nan,t)
    | "POSITIVE_INFINITY" => return (.posInfinity,t)
    | "NEGATIVE_INFINITY" => return (.negInfinity,t)
    | _ => none

def number : Reader Number
  | ⟨.sign b,_,_⟩::ts => do
    let (n,t) ← unsigned ts
    return (if b then n.negate else n,t)
  | ts => unsigned ts

def datum : Reader Datum
  | ⟨.text s,_,_⟩::ts => some (.text s,ts)
  | ⟨.bigint n,_,_⟩::ts => some (.big n,ts)
  | ⟨.word "false",_,_⟩::ts => some (.flag false,ts)
  | ⟨.word "true",_,_⟩::ts => some (.flag true,ts)
  | ⟨.word "undefined",_,_⟩::ts => some (.undef,ts)
  | ⟨.word "null",_,_⟩::ts => some (.null,ts)
  | ts => do
    let (n,t) ← number ts
    return (.number n,t)

def label (t : Tokens) : Option Tokens := do
  if let some t := take [.rp] t then return t
  let (_,t) ← text (← take [.comma] t)
  take [.rp] t

end Read
end JsProof.Test262.NumberFormat
