import Test262StringReplaceThisFrame
import ObjectCallbackFrames
import ObjectArraySearchProbe

/-! An unnamed function expression with no parameters. The regular
expression protocol supplies undefined as the receiver. OrdinaryCallBindThis
uses the strictness of the expression body. The debug trace is disjoint
from object state and is not addressable by the source fragment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceThis
open Objects
open Values (Text Datum)
open StringScripts (World State operations)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open StringPatternBorrow (initial)

open Strings.CallbackLog (bindThis)
open StringPatternReplace (text)

inductive Branch where
  | choose (yes no : Text)
  | requireUndefined (otherwise : Text)
  deriving Lean.ToExpr

structure Body where
  strict : Bool
  branch : Branch
  deriving Lean.ToExpr

def marker (b : Body) := if b.strict then "callback.strict" else "callback.sloppy"

def traceCall (b : Body) (h : World) : World :=
  {h with extra.ticks := marker b :: h.extra.ticks}

def branch (inst : Branch) (self : Objects.Value) (h : World) : Outcome State Objects.Value :=
  let same := ArraySearch.equal .indexOf self (.object globalId)
  match inst with
  | .choose yes no => (.normal (text (if same then yes else no)),h)
  | .requireUndefined ret =>
    if same then StringScripts.raiseError h
    else if !ArraySearch.equal .indexOf self .undef then StringScripts.raiseError h
    else (.normal (text ret),h)

def applyBody (name : String) (b : Body) (h : World) (self : Objects.Value) :
    Option (Outcome State Objects.Value) := do
  guard (decide (self = .undef))
  guard ((globalRead name).check h)
  return branch b.branch (bindThis b.strict globalId) (traceCall b h)

def Applied (name : String) (b : Body) (h : World) (self : Objects.Value)
    (out : Outcome State Objects.Value) :=
  self = .undef ∧
  (∀ box, ArrayCallback.BindsThis box globalId h b.strict self (bindThis b.strict globalId) h) ∧
  (globalRead name).Read h ∧ out = branch b.branch (bindThis b.strict globalId) (traceCall b h)

theorem bound (h : World) (strict : Bool) (box : Assign.Boxing State) :
    ArrayCallback.BindsThis box globalId h strict .undef (bindThis strict globalId) h := by
  cases strict
  · exact .undef
  · exact .exactValue

theorem applied (ok : applyBody name b h self = some out) : Applied name b h self out := by
  obtain ⟨_,receiver,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,read,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  have undef := of_decide_eq_true (GeneratorMeta.guarded receiver)
  subst self
  exact ⟨rfl,bound h b.strict,RegExpMatch.Lookup.read (GeneratorMeta.guarded read),rfl⟩

theorem switched (h : World) (x y : Text) :
    branch (.choose x y) (bindThis false globalId) h = (.normal (text x),h) ∧
    branch (.choose x y) (bindThis true globalId) h = (.normal (text y),h) := ⟨rfl,rfl⟩

theorem leaks (h : World) (x : Text) :
    branch (.requireUndefined x) (bindThis false globalId) h = StringScripts.raiseError h ∧
    branch (.requireUndefined x) (bindThis true globalId) h = (.normal (text x),h) := ⟨rfl,rfl⟩

end JsProof.Test262.StringReplaceThis
