import Test262RegExpCallbackBridge

/-! Allocation order follows evaluation of the two declaration forms.
The replacement function is created either before the inline regexp,
or after the captured exec closure and its result object. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCallback
open Objects
open StringScripts (World proto)
open RegExpIterator (functionPrototype)
open RegExpMatch (resolve Resolved resolved)
open RegExpSubstitution (applyCall Applied applied_iff)
open Values (Text)

inductive Site where
  | inline (pat : RegExpSyntax.Literal)
  | overrideExec (pat : RegExpSyntax.Literal) (fields : RegExpResult.Fields)
  deriving Lean.ToExpr

structure Context where
  prior : Library
  fn : ObjectId
  rx : ObjectId

def allocate (h : World) := h.allocate (proto functionPrototype)

def prepare : Site → Option (Context × World)
  | .inline p =>
    let (fn,t) := allocate RegExpProtocol.initial
    let (c,h) := RegExpCursor.create p t
    some (⟨RegExpMatches.ops (some ⟨c,p.flags⟩) [],fn,c.id⟩,h)
  | .overrideExec p fields => do
    let (src,h) ← RegExpResult.setup p fields
    let (fn,t) := allocate h
    return (⟨RegExpResult.ops src,fn,src.rx⟩,t)

inductive Prepared : Site → Context → World → Prop where
  | inline (p : RegExpSyntax.Literal) (c : RegExpCursor.Context) :
      allocate RegExpProtocol.initial = (fn,t) →
      RegExpProtocol.initial.node fn = none →
      RegExpCursor.create p t = (c,h) →
      Prepared (.inline p) ⟨RegExpMatches.ops (some ⟨c,p.flags⟩) [],fn,c.id⟩ h
  | custom (src : RegExpResult.Context) : RegExpResult.Ready p fields src h →
      allocate h = (fn,t) → h.node fn = none →
      Prepared (.overrideExec p fields) ⟨RegExpResult.ops src,fn,src.rx⟩ t

theorem prepared (ok : prepare site = some (c,h)) : Prepared site c h := by
  cases site with
  | inline p =>
    cases ok
    exact .inline p _ rfl (RegExpProtocol.initial.allocate_fresh (proto functionPrototype)) rfl
  | overrideExec p fields =>
    rw [prepare] at ok
    obtain ⟨⟨src,t⟩,made,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    exact .custom src (RegExpResult.ready made) rfl (t.allocate_fresh (proto functionPrototype))

def path (c : Context) := RegExpProtocol.Kind.replace.path c.rx

def invoke (c : Context) (act : Action) (h : World) (s : Text) : Option Reply :=
  if resolve h (path c) then
    applyCall (install c.prior c.fn act) h (.object c.rx) (RegExpResult.text s) (.object c.fn)
  else none

def Invoked (c : Context) (act : Action) (h : World) (s : Text) (out : Reply) :=
  Resolved h (path c) ∧
  Applied (install c.prior c.fn act) h (.object c.rx) (RegExpResult.text s) (.object c.fn) out

theorem invoked (ok : invoke c act h s = some out) : Invoked c act h s out := by
  rw [invoke] at ok
  split at ok
  next found => exact ⟨resolved found,applied_iff.mp ok⟩
  next => cases ok

end JsProof.Test262.RegExpCallback
