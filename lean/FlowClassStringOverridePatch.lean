import FlowClassStringOverrideInput

/-! Read and save the original method before installing the replacement on the same prototype object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringOverride.OverrideFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State getter)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open StringCoercion (Frame)
open StringCoercion.ScopeFlow (heap)
open StringFactory (keys)

open RegExpMatch.AccessFlow (load load_effect)
open StringMember.MemberFlow (members members_iff)
open StringSplitOrder (Body)
open Conversion (toStringKey)

def start : Frame := ⟨initial,[]⟩

def install (k : Family) (b : Body) : Flow.Linear.Code Frame V :=
  (heap.embed (load k.id toStringKey)).bind fun old =>
  (members .assignment k.id [overrideField b]).bind fun _ => .done old

theorem install_iff {k b old f} :
    Flow.Runs machine (install k b) start old f ↔ Patched k b old f := by
  rw [install,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨v,_,get,next⟩
    obtain ⟨t,read,rfl⟩ := heap.frame.mp get
    rw [Flow.Linear.runs_iff,load_effect] at read
    have same := Option.some.inj (read.symm.trans (StringMutation.read_iff.mpr (saved k)))
    cases same
    obtain ⟨_,_,writes,done⟩ := Flow.Runs.bind_iff.mp next
    cases done
    exact ⟨rfl,saved k,members_iff.mp writes⟩
  rintro ⟨_,read,writes⟩
  exact ⟨old,_,heap.frame.mpr ⟨initial,Flow.Linear.runs_iff.mpr ((load_effect ..).trans
    (StringMutation.read_iff.mpr read)),rfl⟩,.bind (members_iff.mpr writes) .done⟩

end JsProof.Test262.StringOverride.OverrideFlow
