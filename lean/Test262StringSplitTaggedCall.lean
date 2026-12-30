import Test262StringSplitTaggedRealm

/-! For a missing separator and limit both editions skip custom
dispatch. The conversion to "undefined" is still performed, but its
text must never be searched for inside the original receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSplitTagged
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey arrayFn)

open StringSplitOrder (Methods uint Log)

def library (ms : Methods) : Strings.Protocol.Ops State :=
  {StringSplit.dispatch with strings := ops ms}

def convertedUndefined := Tagging.ascii "undefined"

def events (i : ObjectId) (s : Text) (t : World) : Log :=
  ⟨.normal (.text convertedUndefined),t,[.text (.object i) (.normal s),
    .text .undef (.normal convertedUndefined)]⟩

theorem unhooked (ms : Methods) (i : ObjectId) (h : World) :
    ∀ ed, Strings.Protocol.Executed ed (library ms) ⟨.split,.object i,.undef,.undef⟩ h
      (.normal none,h) := by
  intro ed
  apply Strings.Protocol.run_iff.mp
  cases ed <;> rfl

theorem whole (cast : Strings.toText (ops ms) h (.object i) = some (.normal s,t)) :
    Strings.SplitOrder.Executed uint (ops ms) h (.object i) .undef .undef
      (events i s t) (.normal [s]) := by
  have sep : Strings.toText (ops ms) t .undef = some (.normal convertedUndefined,t) := by
    exact Strings.coerce_iff.mpr (.value (Conversion.Exotic.run_iff.mp rfl) rfl)
  have trace : (Strings.SplitOrder.plan (.object i) .undef .undef).run (ops ms) h =
      some (events i s t) :=
    Strings.SplitOrder.normal_iff.mpr ⟨s,t,none,t,convertedUndefined,cast,.default,sep,rfl,rfl⟩
  apply Strings.SplitOrder.execute_iff.mp
  rw [Strings.SplitOrder.run,trace]
  rfl

def invoke (i : ObjectId) (h : World) (ms : Methods) : Option (Text × World) := do
  let t ← StringSplit.copy h i
  let (.normal f,u) ← StringSplit.lookup t (.object i) splitKey | none
  guard (decide (f = splitFn))
  let (.normal s,v) ← Strings.toText (ops ms) u (.object i) | none
  return (s,v)

def Invoked (i : ObjectId) (h : World) (ms : Methods) (s : Text) (v : World) :=
  ∃ t u, StringSplit.Copied h i t ∧ StringSplit.Lookup t splitKey splitFn (.object i) u ∧
    (∀ ed, Strings.Protocol.Executed ed (library ms) ⟨.split,.object i,.undef,.undef⟩ u
      (.normal none,u)) ∧
    Strings.SplitOrder.Executed uint (ops ms) u (.object i) .undef .undef
      (events i s v) (.normal [s])

theorem invoked (ok : invoke i h ms = some (s,v)) : Invoked i h ms s v := by
  obtain ⟨t,written,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next f u =>
    obtain ⟨_,identity,remaining⟩ := Assign.bind_some_iff.mp rest
    have same := of_decide_eq_true (GeneratorMeta.guarded identity)
    subst f
    obtain ⟨_,cast,done⟩ := Assign.bind_some_iff.mp remaining
    split at done
    next =>
      cases done
      exact ⟨t,u,StringSplit.copied written,StringSplit.looked read,unhooked ms i u,whole cast⟩
    next => cases done
  next => cases rest

end JsProof.Test262.StringSplitTagged
