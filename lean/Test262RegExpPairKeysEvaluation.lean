import Test262RegExpReferences
import Test262RegExpSequenceBinding
import Test262RegExpGroupView

/-! Read the actual index array returned by a fresh match or through
an initialized local reference. A caller can allocate the left operand
of compareArray first and pass its updated heap to this evaluator. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpPairKeys
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpGroupView (child Child accessed)

def indices (e : RegExpMeasured.Expr) (h : World) : Option (ObjectId × World) := do
  let (.object i,t) ← evaluate e h | none
  let j ← child t i RegExpIndices.key
  return (j,t)

def Indexed (e : RegExpMeasured.Expr) (h : World) (j : ObjectId) (t : World) :=
  ∃ i, Evaluated e h (.object i) t ∧ Child t i RegExpIndices.key j

theorem indexed (ok : indices e h = some (j,t)) : Indexed e h j t := by
  obtain ⟨⟨v,u⟩,hit,more⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | object i =>
    obtain ⟨_,found,last⟩ := Assign.bind_some_iff.mp more
    cases last
    exact ⟨i,evaluated hit,accessed found⟩
  | primitive | symbol => cases more

inductive Base where
  | call (e : RegExpMeasured.Expr)
  | localRef (e : Env) (name : String) (i : ObjectId)

def array (h : World) : Base → Option (ObjectId × World)
  | .call e => indices e h
  | .localRef e k i =>
    if e.read (.script false) (key k) = some (.object i) then some (i,h) else none

inductive ArrayRef (h : World) : Base → ObjectId → World → Prop where
  | call : Indexed e h i t → ArrayRef h (.call e) i t
  | localRef : (∀ strict, Env.read e (.script strict) (key k) = some (.object i)) →
      ArrayRef h (.localRef e k i) i h

theorem referenced (ok : array h b = some (i,t)) : ArrayRef h b i t := by
  cases b with
  | call => exact .call (indexed ok)
  | localRef =>
    rw [array] at ok
    split at ok
    next read =>
      cases ok
      exact .localRef fun strict => (RegExpSequence.either_read _ _ strict).trans read
    next => cases ok

def property (h : World) (b : Base) : Option (ObjectId × World) := do
  let (i,t) ← array h b
  let g ← RegExpShadow.ref i t
  return (g,t)

def Property (h : World) (b : Base) (g : ObjectId) (t : World) :=
  ∃ i, ArrayRef h b i t ∧ RegExpShadow.Group i g t

theorem property_ok (ok : property h b = some (g,t)) : Property h b g t := by
  obtain ⟨⟨i,w⟩,first,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,found,last⟩ := Assign.bind_some_iff.mp more
  cases last
  exact ⟨i,referenced first,RegExpShadow.reference found⟩

end JsProof.Test262.RegExpPairKeys
