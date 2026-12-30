import Test262RegExpNamedSeparator
import Test262RegExpTextCollectMap
import Test262RegExpUnitNext

/-! Intrinsic matchAll creates a fresh matcher from the original source
and flags. Its internal matcher is separate from the state retained
by the original literal and from the returned iterator object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpNamedIterator
open Objects
open Values (Text Datum)
open StringScripts (World State getter)
open RegExpMatchAll renaming Result → Iterator
open RegExpNamedSeparator (Literal)
open RegExpTemplate (text)
open StringMatchIterator (ctor)
open RegExpMatch (Construct)

structure Site where
  raw : Text
  id : ObjectId
  scope : StringFlags.Scope
  pattern : Literal

def Site.self (x : Site) := Objects.Value.object x.id

def intrinsic (x : Site) : RegExpConstructor.Ops State :=
  {RegExpMatch.nativeOps x.scope x.id none with
    original := fun i => if i = x.id then some x.raw else none
    accepts := fun body flags => decide (body = x.raw ∧ flags = [103])}

def construct (x : Site) : Construct := fun h c i flags =>
  if c = ctor then RegExpConstructor.run (intrinsic x) h i flags else none

theorem built (ok : construct x h c i flags = some out) :
    c = ctor ∧ RegExpConstructor.Built (intrinsic x) h i flags out := by
  unfold construct at ok
  split at ok
  next selected => exact ⟨selected,RegExpConstructor.run_iff.mp ok⟩
  next => cases ok

theorem original (x : Site) (isRx : Bool) (h : World) :
    RegExpConstructor.Selected (intrinsic x) x.id isRx h (.normal (text x.raw),h) := by
  apply RegExpConstructor.branded _ isRx h
  simp only [intrinsic,ite_true]

def matchOps (x : Site) := RegExpMatch.operations x.scope none (construct x)

def linked (x : Site) (s : Text) (q : Iterator) :=
  decide (q.source = s ∧ q.observed = [103] ∧ q.matcher.pattern = some x.raw ∧
    q.matcher.flags = some [103] ∧ q.matcher.id ≠ x.id ∧ q.id ≠ q.matcher.id ∧ q.id ≠ x.id)

structure Linked (x : Site) (s : Text) (q : Iterator) : Prop where
  subject : q.source = s
  pattern : q.matcher.pattern = some x.raw
  flags : q.matcher.flags = some [103]
  captured : q.observed = [103]
  global : q.request.global = true
  ordinary : q.request.unicode = false
  fresh : q.matcher.id ≠ x.id ∧ q.id ≠ q.matcher.id ∧ q.id ≠ x.id

theorem linked_ok (ok : linked x s q = true) : Linked x s q := by
  obtain ⟨src,seen,pattern,flags,ids⟩ := of_decide_eq_true ok
  exact ⟨src,pattern,flags,seen,by rw [RegExpMatchAll.Result.request,seen];rfl,
    by rw [RegExpMatchAll.Result.request,seen];rfl,ids⟩

end JsProof.Test262.RegExpNamedIterator
