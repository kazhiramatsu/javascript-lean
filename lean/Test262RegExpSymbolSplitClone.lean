import Test262RegExpSplitCollect
import Test262RegExpSymbolCall

/-! Recompile the actual body against its canonical flags with y
added. Only the clone returned by the species construction gets that
matcher. Decode and dispatch use its pattern and flags, including i. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpSymbolSplit
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open RegExpSymbolCall (Header binding prepare Prepared prepared encodePath)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpModifier (Source createRx entered Entered)
open RegExpContext (Literal)
open RegExpTemplate (text)
open RegExpMatchAll (Matcher)
open StringMatchIterator (ctor builtinExec)

def flags (x : Source) :=
  RegExpSplit.sticky (RegExpFlags.canonical x.x.code RegExpFlags.order)

def clone (x : Source) := RegExpModifier.compile ⟨x.x.pattern,some (flags x)⟩

def intrinsic (scope : StringFlags.Scope) (i : ObjectId) (x : Source) :
    RegExpConstructor.Ops State :=
  {RegExpMatch.nativeOps scope i none with
    original := fun j => if i = j then some x.x.pattern else none
    accepts := fun body f => decide (body = x.x.pattern ∧ f = flags x)}

def build (scope : StringFlags.Scope) (x : Source) : RegExpMatch.Construct :=
  fun h c i f =>
    if c = ctor then RegExpConstructor.run (intrinsic scope i x) h i f else none

theorem built : build scope x h c i f = some out ↔
    c = ctor ∧ RegExpConstructor.Built (intrinsic scope i x) h i f out := by
  rw [build]
  split
  next yes => rw [and_iff_right yes,RegExpConstructor.run_iff]
  next no =>
    constructor
    · intro eq;cases eq
    · intro bad;exact False.elim (no bad.1)

def slots (x : Source) (p : Literal) (m : Matcher) : Objects.RegExpContext.Entry.Slots := fun i =>
  if i = m.id ∧ m.pattern = some x.x.pattern ∧ m.flags = some (flags x)
  then some p.rule else none

def execution (x : Source) (p : Literal) (m : Matcher) :=
  Objects.RegExpContext.Entry.dispatch RegExpSteps.ops (slots x p m) builtinExec

def ops (scope : StringFlags.Scope) (x : Source) (p : Literal) : RegExpSplit.Ops State :=
  ⟨RegExpMatch.operations scope none (build scope x),execution x p,
    RegExpSteps.ops.arrayPrototype,RegExpParts.budget,512⟩

theorem slot (x : Source) (p : Literal) (i : ObjectId) :
    slots x p (RegExpConstructor.ready i x.x.pattern (flags x)) i = some p.rule :=
  ite_eq_left ⟨rfl,rfl,rfl⟩

structure Row where
  source : Source
  subject : Text
  limit : Option Nat
  expected : Text
  deriving Lean.ToExpr

def Row.bound (x : Row) : Objects.Value :=
  match x.limit with
  | none => .undef
  | some n => .primitive (.number (.ofNat n))

def splitCall (x : Row) (scope : StringFlags.Scope) (rx : ObjectId) (h : World) :
    Option (ObjectId × World) := do
  let p ← clone x.source
  if p.rule.sticky then
    let (j,t) ← RegExpSplitCollect.run (ops scope x.source p) h rx x.subject x.bound
    let _ ← t.node j
    return (j,t)
  else none

def Split (x : Row) (scope : StringFlags.Scope) (rx : ObjectId) (h : World) (j : ObjectId)
    (t : World) :=
  ∃ p, clone x.source = some p ∧ p.rule.sticky = true ∧
    RegExpSplitCollect.Trace (ops scope x.source p) h rx x.subject x.bound j t ∧
    RegExpSplit.Applied (ops scope x.source p) h (.object rx) (text x.subject) x.bound
      (.normal (.object j),t) ∧ RegExpArrayResult.Classified 1 j t

theorem separated (ok : splitCall x scope rx h = some (j,t)) : Split x scope rx h j t := by
  obtain ⟨p,compiled,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next sticky =>
    obtain ⟨⟨arr,v⟩,run,next⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,node,last⟩ := Assign.bind_some_iff.mp next
    cases last
    obtain ⟨trace,call⟩ := RegExpSplitCollect.executed run
    exact ⟨p,compiled,sticky,trace,call,RegExpSplit.classified call node⟩
  next => cases rest

end JsProof.Test262.RegExpSymbolSplit
