import Test262IntlSignPartsRead
import ObjectIntlSpeedEntries
import Test262IntlLocaleCut

/-!
Preserve the sign token and the contiguous thousandth. Fold only two
fixed punctuated property prefixes of dense part literals. Non-markup
strings are decoded by the ordinary UTF-16 lexer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSpeed
open Values Objects


open Intl.Sign (Site Parts Piece)
open Intl.Speed (Width Table Sample UnitName)
open Intl.Options (ascii)
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (Reader take)

abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def next : IntlLocaleCut.Step := fun line c cs =>
  match c,cs with
  | '0','.'::'0'::'0'::'1'::t => some (.symbol (.word "#milli"),t)
  | '{','"'::'t'::'y'::'p'::'e'::'"'::':'::t => some (.symbol (.word "#kind"),t)
  | ',','"'::'v'::'a'::'l'::'u'::'e'::'"'::':'::t => some (.symbol (.word "#value"),t)
  | _,_ => IntlSign.Read.token line c cs

def lexAll := IntlLocaleCut.lexAll next

inductive Style where
  | string | parts | meter
  deriving DecidableEq, Repr, Lean.ToExpr

abbrev Row (α : Type) := Sample × Table α
inductive Program where
  | string (l : Site) (rows : List (Row Text))
  | parts (l : Site) (rows : List (Row Parts))
  | meter (xs : List Sample)
  deriving Repr, Lean.ToExpr

namespace Read
def lit (s : String) := Lexeme.str (ascii s)
def number : Reader Sample
  | ⟨.minus,_⟩::⟨.number 987,_⟩::t => some (.minusBig,t)
  | ⟨.minus,_⟩::⟨.word "#milli",_⟩::t => some (.minusSmall,t)
  | ⟨.minus,_⟩::⟨.number 0,_⟩::t => some (.minusZero,t)
  | ⟨.number 0,_⟩::t => some (.zero,t)
  | ⟨.word "#milli",_⟩::t => some (.small,t)
  | ⟨.number 987,_⟩::t => some (.big,t)
  | _ => none

def record : Reader Piece
  | ⟨.word "#kind",_⟩::⟨.str k,_⟩::⟨.word "#value",_⟩::⟨.str v,_⟩::⟨.rc,_⟩::t => some ((k,v),t)
  | ⟨.lc,_⟩::⟨.word "type",_⟩::⟨.colon,_⟩::⟨.str k,_⟩::⟨.comma,_⟩::
    ⟨.word "value",_⟩::⟨.colon,_⟩::⟨.str v,_⟩::⟨.rc,_⟩::t => some ((k,v),t)
  | _ => none

def output (ts : Tokens) : Option (Parts × Tokens) := do
  IntlNumeral.Read.rows record 8 (← take [.lb] ts)

def table {α : Type} (read : Reader α) (ts : Tokens) : Option (Table α × Tokens) := do
  let (x,t) ← read (← take [.lc,lit "short",.colon] ts)
  let (y,t) ← read (← take [.comma,lit "narrow",.colon] t)
  let (z,t) ← read (← take [.comma,lit "long",.colon] t)
  return (⟨x,y,z⟩,← take [.rc] (IntlNumeral.Read.comma t))

def row {α : Type} (read : Reader α) (ts : Tokens) : Option (Row α × Tokens) := do
  let (x,t) ← number (← take [.lb] ts)
  let (ys,t) ← table read (← take [.comma] t)
  return ((x,ys),← take [.rb] (IntlNumeral.Read.comma t))

def rows {α : Type} (read : Reader α) (ts : Tokens) : Option (List (Row α) × Tokens) := do
  let t ← take [.word "const",.word "tests",.eq,.lb] ts
  let (ys,t) ← IntlNumeral.Read.rows (row read) 6 t
  return (ys,← take [.semi] t)
end Read
end JsProof.Test262.IntlSpeed
