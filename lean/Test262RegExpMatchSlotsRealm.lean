import Test262RegExpResultProbe
import ObjectStringPosition

/-! Retain the actual match array and its indices array in lexical cells.
The borrowed String prototype gains the slice method used by this profile. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMatchSlots
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpIterator (functionPrototype)

def base := RegExpResultProbe.initial
def sliceId := base.nodes.length
def owner := StringPattern.stringProto
def initial : World :=
  let o := (base.node owner).getD {}
  let h := base.setNode owner (o.put (key "slice") (BoxedBrand.link sliceId))
  (h.allocate (proto functionPrototype)).2

theorem method_link :
    initial.node sliceId = some (proto functionPrototype) ∧
    ∀ s, Get getter initial owner (key "slice") (.primitive (.text s)) 3
      (.normal (.object sliceId),initial) := ⟨rfl,fun _ => get_iff.mpr rfl⟩

structure Input where
  subject : String
  result : String
  pairs : String
  source : Text
  pattern : Literal
  deriving Lean.ToExpr

def Input.names (x : Input) := [x.subject,x.result,x.pairs]

def Input.receiver (x : Input) := Objects.Value.primitive (.text x.source)

def Input.expr (x : Input) : RegExpMeasured.Expr := ⟨.exec,x.pattern,x.source⟩

structure Slots where
  result : ObjectId
  pairs : ObjectId
  deriving Lean.ToExpr

def live (x : Input) (s : Slots) (e : Env) :=
  decide (e.read (.script false) (key x.subject) = some x.receiver) &&
  decide (e.read (.script false) (key x.result) = some (.object s.result)) &&
  decide (e.read (.script false) (key x.pairs) = some (.object s.pairs))

def Live (x : Input) (s : Slots) (strict : Bool) (e : Env) :=
  e.read (.script strict) (key x.subject) = some x.receiver ∧
  e.read (.script strict) (key x.result) = some (.object s.result) ∧
  e.read (.script strict) (key x.pairs) = some (.object s.pairs)

theorem retained (ok : live x s e = true) (strict : Bool) : Live x s strict e := by
  obtain ⟨first,pairs⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨input,result⟩ := Bool.and_eq_true_iff.mp first
  unfold Live
  rw [RegExpSequence.either_read e _ strict,RegExpSequence.either_read e (key x.result) strict,
    RegExpSequence.either_read e (key x.pairs) strict]
  exact ⟨of_decide_eq_true input,of_decide_eq_true result,of_decide_eq_true pairs⟩


end JsProof.Test262.RegExpMatchSlots
