import Test262RegExpPairKeysRepeat

/-! Mutable and constant RegExp declarations retain one object identity
across repeated exec calls. No global, sticky or user-defined dispatch. -/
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

open RegExpDirectional (Frame)
open RegExpGroupView (initial)
open RegExpMeasured (Allocated allocate allocated direct Direct direct_ok)

def install (fixed : Bool) (name : String) (others : List String) (p : Literal) :
    Option (Frame × Env × World) := do
  let e ← RegExpTrack.start initial fixed (name::others)
  let (x,h) := allocate p initial
  let next ← e.initialize (key name) (.object x.id)
  return (x,next,h)

def Installed (fixed : Bool) (name : String) (others : List String) (p : Literal)
    (x : Frame) (next : Env) (h : World) :=
  Allocated p initial x h ∧ ∀ strict, ∃ e,
    RegExpTrack.Started initial strict fixed (name::others) e ∧
    RegExpGroupView.Bound strict e name x.id next

theorem installed (ok : install fixed name others p = some (x,next,h)) :
    Installed fixed name others p x next h := by
  obtain ⟨e,scope,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,init,done⟩ := Assign.bind_some_iff.mp more
  cases done
  exact ⟨allocated p initial,fun strict =>
    ⟨e,RegExpTrack.started strict scope,RegExpGroupView.bound strict init⟩⟩

def invoke (name : String) (p : Literal) (x : Frame) (e : Env) (s : Text) (h : World) :
    Option (ObjectId × World) := do
  guard (decide (e.read (.script false) (key name) = some (.object x.id)))
  guard (Strings.allowed s)
  let (.object i,t) ← direct x p.rule s h | none
  return (i,t)

def Invoked (name : String) (p : Literal) (x : Frame) (e : Env) (s : Text)
    (h : World) (i : ObjectId) (t : World) :=
  (∀ strict, e.read (.script strict) (key name) = some (.object x.id)) ∧
  Text.Representable s ∧ Direct x p.rule s h (.object i) t

theorem invoked (ok : invoke name p x e s h = some (i,t)) :
    Invoked name p x e s h i t := by
  obtain ⟨_,read,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,allowed,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨⟨v,u⟩,hit,last⟩ := Assign.bind_some_iff.mp more
  cases v <;> cases last
  exact ⟨fun strict => (RegExpSequence.either_read _ _ strict).trans
    (of_decide_eq_true (GeneratorMeta.guarded read)),
    Strings.allowed_iff.mp (GeneratorMeta.guarded allowed),direct_ok hit⟩

end JsProof.Test262.RegExpPairKeys
