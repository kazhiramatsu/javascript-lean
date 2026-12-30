import Test262RegExpReferencesCompare
import Test262RegExpClosureObject

/-! The first argument to compareArray can allocate an array, create an
ordinary object literal, or call exec or String.prototype.match. Each
case supplies the initial heap for the evaluation of the second argument. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpReferences
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpMeasured (evaluate Evaluated evaluated)
open PrimitiveHome (key)

open RegExpGroupView (factory elements)
abbrev Fields := List (String × Text)

def entries (fs : Fields) : RegExpClosures.Fields :=
  fs.map fun f => (key f.1,.data (.text f.2))

inductive Operand where
  | literal (xs : List Datum)
  | regexp (e : RegExpMeasured.Expr)
  | record (fields : Fields)
  deriving Lean.ToExpr

def left (h : World) : Operand → Option (ObjectId × World)
  | .literal xs => Enumerate.create factory h (elements xs)
  | .regexp e => do
    let (.object i,t) ← evaluate e h | none
    return (i,t)
  | .record fs => do
    let (.object i,t) ← RegExpClosures.create {heap := h} (.object (entries fs)) | none
    return (i,t.heap)

inductive Left (h : World) : Operand → ObjectId → World → Prop where
  | literal : Enumerate.Created factory h (elements xs) i t → Left h (.literal xs) i t
  | regexp : Evaluated e h (.object i) t → Left h (.regexp e) i t
  | record : RegExpClosures.Created {heap := h} (.object (entries fs)) (.object i) t →
      Left h (.record fs) i t.heap

theorem left_done (ok : left h a = some (i,t)) : Left h a i t := by
  cases a with
  | literal => exact .literal (Enumerate.created ok)
  | regexp =>
    obtain ⟨⟨v,u⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases v <;> cases done
    exact .regexp (evaluated hit)
  | record =>
    obtain ⟨⟨v,u⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases v <;> cases done
    exact .record (RegExpClosures.created hit)

end JsProof.Test262.RegExpReferences
