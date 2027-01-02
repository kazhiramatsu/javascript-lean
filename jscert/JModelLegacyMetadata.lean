import JModelLegacyScript
import FlowPropertiesState

/-!
The descriptor helper attempts a write, observes the value, restores
writable properties and deletes the configurable descriptor. Its full
post-state is available to a subsequent computation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Accessors
open Test262 Test262.LegacyAccessors
open PropertyComposition (Invocation probe probe_iff final_heap)
open Flow (Plan Runs System)
open Flow.ObjectEffect (require require_iff)
abbrev Store := LegacyAccessors.World
abbrev ActionCode := Task PropertyComposition.Invocation Unit
variable {sys : System Store PropertyComposition.Invocation Unit} {h t : Store} {d : LegacyAccessors.Metadata}

def trial (d : LegacyAccessors.Metadata) : ActionCode Unit :=
  match d.request with
  | none => .blocked "unsupported legacy method description"
  | some q =>
    (require (decide (d.expected = q.fields ∧ q.old ≠ q.trial))).bind fun _ =>
      probe LegacyAccessors.call q.id d.k q.old q.trial q.writable

def Trial (d : LegacyAccessors.Metadata) (h t : Store) : Prop :=
  ∃ q, d.request = some q ∧ d.expected = q.fields ∧ q.old ≠ q.trial ∧
    Properties.Probed LegacyAccessors.call h q.id d.k q.old q.trial q.writable t

theorem trial_iff : Runs sys (trial d) h () t ↔ Trial d h t := by
  rw [trial]
  cases exactRequest : d.request with
  | none =>
    constructor
    · intro bad
      cases bad
    · rintro ⟨q,bad,_⟩
      rw [exactRequest] at bad
      cases bad
  | some q =>
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,_,allowed,ran⟩
      obtain ⟨yes,rfl⟩ := require_iff.mp allowed
      obtain ⟨eq,ne⟩ := of_decide_eq_true yes
      exact ⟨q,exactRequest,eq,ne,probe_iff.mp ran⟩
    · rintro ⟨q',e,eq,ne,ran⟩
      cases exactRequest.symm.trans e
      exact ⟨(),_,require_iff.mpr ⟨decide_eq_true ⟨eq,ne⟩,rfl⟩,probe_iff.mpr ran⟩

theorem deleted (ok : Runs sys (trial d) h () t) :
    ∃ q o, d.request = some q ∧ h.node q.id = some o ∧
      o.own d.k = some (.data q.old q.writable false true) ∧
      t = h.setNode q.id (o.erase d.k) := by
  obtain ⟨q,req,_,_,ran⟩ := trial_iff.mp ok
  obtain ⟨o,node,own,delete⟩ := final_heap ran
  exact ⟨q,o,req,node,own,delete⟩

end JsProof.JSCert.Registered.Accessors
