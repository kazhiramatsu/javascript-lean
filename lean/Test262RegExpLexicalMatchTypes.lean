import Test262RegExpTrackBindings
import Test262RegExpModifier
import ObjectRegExpRepeatWidth

/-! A Script with fresh lexical cells and retained RegExp instances.
The private matcher table is indexed by object identity. Lexical
read and initialization never update the object heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLexicalMatch
open Objects
open Values (Datum)
open TopLevel (Env)
open RegExpContext (Literal)

inductive Operand where
  | constant (d : Datum)
  | variableRef (name : String)
  deriving Lean.ToExpr

inductive Init where
  | value (arg : Operand)
  | create (s : RegExpModifier.Source)
  | exec (rx : String) (input : Operand)
  deriving Lean.ToExpr

structure Observation where
  name : String
  field : Option Objects.Key
  expected : Operand
  equal : Bool
  deriving Lean.ToExpr

inductive Statement where
  | bind (name : String) (rhs : Init)
  | compare (o : Observation)
  deriving Lean.ToExpr

structure Program where
  fixed : Bool
  rows : List Statement
  deriving Lean.ToExpr

def names : List Statement → List String
  | [] => []
  | .bind n _ :: ts => n :: names ts
  | .compare _ :: ts => names ts

structure Store where
  realm : StringFlags.Realm
  slots : List (ObjectId × Literal)

def find (i : ObjectId) : List (ObjectId × Literal) → Option Literal
  | [] => none
  | (j,p) :: rest => if i = j then some p else find i rest

def Store.add (u : Store) (i : ObjectId) (p : Literal) (r : StringFlags.Realm) : Store :=
  ⟨r,(i,p) :: u.slots⟩

def Store.afterCall (u : Store) (h : StringScripts.World) : Store :=
  {u with realm := {u.realm with heap := h}}

theorem inserted (u : Store) (i : ObjectId) (p : Literal) (r : StringFlags.Realm) :
    find i (u.add i p r).slots = some p := by rw [Store.add,find,ite_eq_left rfl]

theorem retained (u : Store) (ne : j ≠ i) (p : Literal) (r : StringFlags.Realm) :
    find j (u.add i p r).slots = find j u.slots := by rw [Store.add,find,ite_eq_right ne]

theorem same_slot (u : Store) (i : ObjectId) (h : StringScripts.World) :
    find i (u.afterCall h).slots = find i u.slots := rfl

def initial : Store := ⟨RegExpModifier.initial,[]⟩

end JsProof.Test262.RegExpLexicalMatch
