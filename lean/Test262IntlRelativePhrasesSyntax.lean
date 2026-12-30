import ObjectIntlPhraseForm
import Test262IntlRelativePhrasesLex

/-!
Represent the source's own expectations separately from locale
patterns. The helper returning an exception object and the computed
array in the numeric-auto string variant have distinct rules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelativePhrases
open Values Objects


open Intl.Phrase
open Intl.Options (ascii)

structure Row where
  unit : UnitId
  forms : Inflected
  special : List (Text × Text) := []
  deriving Repr, Lean.ToExpr

def Row.get (row : Row) (key : Text) := row.special.lookup key

inductive PhraseExpr where
  | fixed (t : Text)
  | template (before : Text) (field : Option Form) (after : Text)
  | access (index : Nat)
  deriving Repr, Lean.ToExpr

def indices : List Text := [[49],[48],[48],[45,49]]

def PhraseExpr.eval (r : Row) : PhraseExpr → Option Text
  | .fixed t => some t
  | .template a field b =>
    let v := match field with
      | none => r.unit.word
      | some f => r.forms.choose f
    some (a ++ v ++ b)
  | .access i => (indices.drop i).head?.bind r.get

structure Field where
  kind : Text
  value : PhraseExpr
  includesUnit : Bool
  deriving Repr, Lean.ToExpr

def Field.eval (row : Row) (f : Field) : Option Intl.Relative.Part := do
  let val ← f.value.eval row
  return ⟨f.kind,val,if f.includesUnit then some row.unit.word else none⟩

def fields (row : Row) : List Field → Option (List Intl.Relative.Part)
  | [] => some []
  | x::xs => do return (← x.eval row)::(← fields row xs)

inductive Assertion where
  | string (x : PhraseExpr)
  | parts (k : Option Text) (xs : List Field)
  deriving Repr, Lean.ToExpr

structure Check where
  input : Sample
  expected : Assertion
  deriving Repr, Lean.ToExpr

structure Program where
  layout : Layout
  array : Bool
  rows : List Row
  checks : List Check
  deriving Repr, Lean.ToExpr

namespace Read
open PromiseMethod (Reader take)
abbrev Words := List Runtime.Lexeme

def string : Reader Text
  | ⟨.str s,_⟩::t => some (s,t)
  | _ => none

def symbol : Reader Text := fun ts => do string (← take [.word "#template"] ts)

def literal (s : String) := Runtime.Lexeme.str (ascii s)

def comma : Tokens → Tokens
  | ⟨.comma,_⟩::t => t
  | t => t

def elements {α : Type} (stop : Runtime.Lexeme) (read : Reader α) :
    Nat → Reader (List α)
  | 0,_ => none
  | _+1,[] => none
  | n+1,t::ts => do
    if t.lexeme = stop then return ([],ts)
    let (x,u::tail) ← read (t::ts) | none
    if u.lexeme = stop then return ([x],tail)
    guard (u.lexeme = .comma)
    let (xs,rest) ← elements stop read n tail
    return (x::xs,rest)

def item : Reader UnitId := fun ts => do
  let (s,t) ← string ts
  let some u := units.find? fun w => decide (s = w.word) | none
  return (u,t)

def short : Reader Inflected := fun ts => do
  let (v,t) ← string (← take [.lb] ts)
  if let ⟨.comma,_⟩::u := t then
    let (plural,tail) ← string u
    return (⟨v,plural,plural,plural⟩,← take [.rb] tail)
  return (.all v,← take [.rb] t)

end Read
end JsProof.Test262.IntlRelativePhrases
