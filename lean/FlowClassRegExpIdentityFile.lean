import FlowClassRegExpMirror

/-! The same program chooses between aliasing and copy behavior.
    Source display is quantified independently of both initial choices. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpIdentity.IdentityFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open RegExpModifier (Source ctorName entered createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff scopeAfter reconstruct)
open RegExpMatch.AccessFlow (check_effect checked assign assign_effect assigned)
open RegExpContext.ContextFlow (Plan heapCell)
open StringFlags (Realm Scope)
open RegExpCopy (Pair Cloned cloned)
open RegExpCopy.CopyFlow (Represents choose choose_iff identity_native identity_ctor clone clone_iff)
open RegExpCoercion.CoerceFlow (undefinedPlan undefined_iff)
open RegExpUndefined (Form initial)
open PrimitiveHome (key)

open RegExpDisplay (Slots Render)

def program (p : Program) (prior : Slots) (render : Render) : Plan Unit :=
  match p.goal with
  | .aliasing q => alias p.source p.flags q
  | .copy fields => mirror p.source p.flags fields prior render

def Complete (p : Program) :=
  ∀ prior render, ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program p prior render) (initial p.flags)) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  obtain ⟨s,f,goal⟩ := p
  cases goal with
  | aliasing q =>
    constructor
    · intro all
      obtain ⟨t,run⟩ := all (fun _ => none) (fun _ => [])
      exact alias_iff.mp ⟨t,Flow.VM.execution_iff.mp run⟩
    intro ok _ _
    obtain ⟨t,run⟩ := alias_iff.mpr (show Aliased s f q from ok)
    exact ⟨t,Flow.VM.execution_iff.mpr run⟩
  | copy fields =>
    constructor
    · intro all
      apply mirror_iff.mp
      intro prior render
      obtain ⟨t,run⟩ := all prior render
      exact ⟨t,Flow.VM.execution_iff.mp run⟩
    intro ok prior render
    obtain ⟨t,run⟩ := mirror_iff.mpr (show Mirrored s f fields from ok) prior render
    exact ⟨t,Flow.VM.execution_iff.mpr run⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpIdentity.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpIdentity.IdentityFlow
