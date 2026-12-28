import Test262RegExpNameMatchScope
import Test262RegExpShadowObserve

/-! Read actual global and lexical values. Dot selection on groups
and numerical indexing both follow ordinary Get on their respective
objects. A local assignment occurs only after a normal match. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameMatch
open Objects
open Values (Text)
open RegExpIterator (globalId)
open RegExpTemplate (text)
open RegExpShadow (namedValue looked_up ValueRead)
open RegExpMatch (Lookup)
open PrimitiveHome (key)
open StringScripts (World)

inductive Selection where
  | field (raw : Text)
  | index (n : Nat)
  deriving Lean.ToExpr

structure Expect where
  target : Selection
  expected : Text
  deriving Lean.ToExpr

def observe (h : World) (i : ObjectId) (e : Expect) : Bool :=
  match e.target with
  | .field raw => match RegExpIdentifier.decode false raw with
    | some k => namedValue h i (text e.expected) (.named (.string k))
    | none => false
  | .index n => (Lookup.mk i (Assign.indexKey n) (text e.expected)).check h

def Observed (h : World) (i : ObjectId) (e : Expect) :=
  match e.target with
  | .field raw => ∃ k, RegExpIdentifier.Denotes false raw k ∧
      ValueRead h i (text e.expected) (.named (.string k))
  | .index n => (Lookup.mk i (Assign.indexKey n) (text e.expected)).Read h

theorem observed (ok : observe h i e = true) : Observed h i e := by
  rw [observe] at ok
  rw [Observed]
  split
  next raw eq =>
    rw [eq] at ok
    dsimp only at ok
    split at ok
    next k found => exact ⟨k,RegExpIdentifier.decode_iff.mp found,looked_up ok⟩
    next => cases ok
  next n eq => rw [eq] at ok;exact Lookup.read ok

structure Expression where
  name : String
  pattern : Text
  flags : Text
  deriving Lean.ToExpr

def Expression.request (p : Expression) (s : Text) : Request := ⟨s,p.pattern,p.flags⟩

def evaluate (p : Expression) (w : Store) : Option (ObjectId × Store) := do
  let some (.primitive (.text subject)) := w.env.read (.script false) (key p.name) | none
  if (Lookup.mk globalId (key p.name) (text subject)).check w.world then
    let (i,t) ← call (p.request subject) w.world
    return (i,⟨t,w.locals⟩)
  none

def Evaluated (strict : Bool) (p : Expression) (w : Store) (i : ObjectId) (v : Store) :=
  ∃ subject, w.env.read (.script strict) (key p.name) = some (text subject) ∧
    (Lookup.mk globalId (key p.name) (text subject)).Read w.world ∧
    Called (p.request subject) w.world i v.world ∧ v.locals = w.locals

theorem evaluated (ok : evaluate p w = some (i,v)) (strict : Bool) : Evaluated strict p w i v := by
  unfold evaluate at ok
  split at ok
  next s found =>
    split at ok
    next lookup =>
      obtain ⟨⟨_,_⟩,hit,last⟩ := Assign.bind_some_iff.mp ok
      cases last
      exact ⟨s,(read_mode _ _ strict).trans found,Lookup.read lookup,called hit,rfl⟩
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpNameMatch
