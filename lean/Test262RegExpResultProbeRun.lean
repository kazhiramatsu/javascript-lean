import Test262RegExpResultProbeInvoke

/-! Verify both a pair of const declarations and a Script monitoring
a prototype setter through a new result allocation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpResultProbe
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpPairKeys (invoke Invoked invoked)
open RegExpGroupView (Bound bound Child child accessed)

inductive Program where
  | watch (m : Monitor)
  | fixed (owner : String) (pattern : Literal) (name : String) (input field : Text) (flags : Flags)
  deriving Lean.ToExpr

def run : Program → Option World
  | .watch m => do
    let e ← RegExpTrack.start initial false m.names
    let (_,t) ← monitor m e initial
    return t
  | .fixed owner p name s k f => do
    let (x,e,h) ← RegExpPairKeys.install true owner [name] p
    let (i,u) ← invoke owner p x e s h
    let j ← child u i RegExpIndices.key
    let _ ← e.initialize (key name) (.object j)
    verify u j k f

inductive Ran : Program → World → Prop where
  | watch : (∀ strict, RegExpTrack.Started initial strict false m.names e) →
      Monitored m e initial b t → Ran (.watch m) t
  | fixed : RegExpPairKeys.Installed true owner [name] p x e h → Invoked owner p x e s h i u →
      Child u i RegExpIndices.key j → (∀ strict, Bound strict e name j b) →
      VerifiedAt u j k f t → Ran (.fixed owner p name s k f) t

theorem ran (ok : run p = some t) : Ran p t := by
  cases p with
  | watch =>
    obtain ⟨e,scope,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨b,u⟩,watch,last⟩ := Assign.bind_some_iff.mp more
    cases last
    exact .watch (fun strict => RegExpTrack.started strict scope) (monitored watch)
  | fixed =>
    obtain ⟨⟨x,e,h⟩,made,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨i,u⟩,call,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨j,field,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨b,init,probe⟩ := Assign.bind_some_iff.mp more
    exact .fixed (RegExpPairKeys.installed made) (invoked call) (accessed field)
      (fun strict => bound strict init) (verified_at probe)

def check (p : Program) := (run p).isSome
def Verified (p : Program) := ∃ t, Ran p t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some t => exact ⟨t,ran hit⟩

end JsProof.Test262.RegExpResultProbe
