import Test262RegExpQuoteEval
import ObjectGlobalVar

/-! A sequence of arbitrary primitive subjects. Re-resolve the
var and the exec property on each test, and thread the actual heap
through all successful and unsuccessful matches. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpQuote
open Objects
open Values (Text)
open StringScripts (World)
open PrimitiveHome (key)
open RegExpCursor (Method argument invoke Invoked boolean)
open RegExpIterator (globalId)
open RegExpCore (Code)
open RegExpQuotation (Same)

structure Row where
  input : Text
  expected : Bool
  deriving Lean.ToExpr

def receiver (name : String) (i : ObjectId) : RegExpMatch.Lookup := ⟨globalId,key name,.object i⟩

def step (name : String) (p : Code) (i : ObjectId) (h : World) (r : Row) : Option World := do
  if (receiver name i).check h && (Method.exec.lookup i).check h && Strings.allowed r.input then
    let (.normal (.primitive (.flag b)),t) ← invoke ⟨i,p⟩ .test h (argument r.input) | none
    if b = r.expected then return t else none
  else none

structure Observed (name : String) (p : Code) (i : ObjectId) (h : World) (r : Row)
    (t : World) : Prop where
  variableRead : (receiver name i).Read h
  builtin : (Method.exec.lookup i).Read h
  tested : Invoked ⟨i,p⟩ .test h (argument r.input) (.normal (boolean r.expected),t)

theorem observed (ok : step name p i h r = some t) (same : Same p q) : Observed name q i h r t := by
  unfold step at ok
  split at ok
  next ready =>
    obtain ⟨paths,valid⟩ := Bool.and_eq_true_iff.mp ready
    obtain ⟨base,read⟩ := Bool.and_eq_true_iff.mp paths
    have exec := RegExpMatch.Lookup.read read
    obtain ⟨⟨reply,u⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    rw [identical same (Strings.allowed_iff.mp valid) exec] at hit
    split at rest
    next b _ eq =>
      cases eq
      split at rest
      next expect =>
        subst b
        cases rest
        exact ⟨RegExpMatch.Lookup.read base,exec,RegExpCursor.invoked hit⟩
      next => cases rest
    next => cases rest
  next => cases ok

def run (name : String) (p : Code) (i : ObjectId) : World → List Row → Option World
  | h,[] => some h
  | h,r::rs => do
    let t ← step name p i h r
    run name p i t rs

inductive Tests (name : String) (q : Code) (i : ObjectId) : World → List Row → World → Prop
  | done : Tests name q i h [] h
  | more : Observed name q i h r t → Tests name q i t rs u → Tests name q i h (r::rs) u

theorem tests (ok : run name p i h rows = some u) (same : Same p q) : Tests name q i h rows u := by
  induction rows generalizing h with
  | nil => cases ok;exact .done
  | cons r rs ih =>
    rw [run] at ok
    obtain ⟨_,here,more⟩ := Assign.bind_some_iff.mp ok
    exact .more (observed here same) (ih more)

end JsProof.Test262.RegExpQuote
