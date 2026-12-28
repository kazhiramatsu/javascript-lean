import Test262RegExpSplitDynamic
import ObjectRegExpSplitClamp

/-! Replace the inherited exec before splitting a named literal.
The default constructor still clones its internal pattern and flags.
The newly allocated matcher receives the override's cursor store. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitClamp
open Objects
open StringScripts (World State proto getter)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpMatchReject (put written)
open RegExpProtocol (Instance)
open RegExpParts (Literal)
open RegExpSplitDynamic (Body callback Executed called)
open RegExpCallback (install dispatch)
open RegExpExec (execKey)
open PrimitiveHome (key)

def path : List Lookup :=
  [⟨globalId,key "RegExp",.object ctor⟩,
   ⟨ctor,key "prototype",.object StringFlags.prototype⟩]

structure Site where
  i : ObjectId
  fn : ObjectId

def start (p : Literal) (h : World) : Option (Site × World) :=
  let (c,t) := RegExpCursor.create p.parsed h
  if resolve t path then do
    let (fn,u) := RegExpSplitRealm.holder t
    return (⟨c.id,fn⟩,← put u StringFlags.prototype execKey (.object fn))
  else none

def Started (p : Literal) (h : World) (s : Site) (w : World) :=
  ∃ c t u, RegExpCursor.create p.parsed h = (c,t) ∧ c.id = s.i ∧ Resolved t path ∧
    RegExpSplitRealm.holder t = (s.fn,u) ∧
    Objects.Set getter u StringFlags.prototype execKey (.object s.fn)
      (.object StringFlags.prototype) 3 (.normal true,w)

theorem started (ok : start p h = some (s,t)) : Started p h s t := by
  unfold start at ok
  dsimp only at ok
  split at ok
  next found =>
    obtain ⟨w,set,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨_,_,_,rfl,rfl,resolved found,rfl,written set⟩
  next => cases ok

def Site.prior (s : Site) (p : Literal) : RegExpSplit.Ops State :=
  RegExpParts.ops (some ⟨⟨s.i,p.parsed.code⟩,p.parsed.flags⟩) (some p) []

def Site.ops (s : Site) (p : Literal) (b : Body) : RegExpSplit.Ops State :=
  let prev := s.prior p
  {prev with exec := fun m =>
    let lib := {RegExpSplitDynamic.base with exec := prev.exec m}
    (install lib s.fn (callback b)).exec}

theorem replacement (s : Site) (p : Literal) (b : Body) (m : RegExpMatchAll.Matcher)
    (h : World) (subject : Values.Text) :
    let op := (s.ops p b).exec m
    op.strings.conversion.callable h (.object s.fn) = true ∧
    RegExpExec.call op m.id subject (.object s.fn) h =
      callback b h (.object m.id) [.primitive (.text subject)] :=
  dispatch {RegExpSplitDynamic.base with exec := (s.prior p).exec m} s.fn (callback b) h _ _

theorem invoked {s : Site} {m : RegExpMatchAll.Matcher}
    (hit : RegExpExec.call ((s.ops p b).exec m) m.id subject (.object s.fn) h = some out) :
    Executed ⟨.object m.id,[.primitive (.text subject)]⟩ b.result h b.commands out := by
  rw [(replacement s p b m h subject).2] at hit
  exact called hit

end JsProof.Test262.RegExpSplitClamp
