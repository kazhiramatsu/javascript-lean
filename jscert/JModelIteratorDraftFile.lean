import JModelIteratorDraftConstruct

/-!
The source selects either an ordinary descriptor inspection or the constructor rejection. The proposal realm is kept separate from the ES2025 iterator prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorProposal
open Test262 Objects AsyncMachine
open GeneratorMeta (V Store key Probe)
open IteratorDraft (Method graph realm Attempt cursor created)
open Flow.Linear (Code effect fetch insist trace_iff)

def Tested (properties : Bool) : IteratorDraft.Program → Prop
  | .metadata m field q => properties = true ∧ ∃ d t, Ends (metadata m field q) graph d t
  | .construct => properties = false ∧ ∀ calls, Ends (construct calls) realm .typeError cursor.2

variable {properties strict : Bool} {p : IteratorDraft.Program}

theorem tested_iff : Tested properties p ↔ IteratorDraft.Passed properties p := by
  cases p with
  | metadata m field q =>
    constructor
    · rintro ⟨h,d,t,run⟩
      obtain ⟨found,ok⟩ := metadata_iff.mp run
      exact ⟨h,found,d,t,ok⟩
    · rintro ⟨h,found,d,t,ok⟩
      exact ⟨h,d,t,metadata_iff.mpr ⟨found,ok⟩⟩
  | construct =>
    constructor
    · rintro ⟨h,all⟩
      exact ⟨h,(construct_iff.mp (all (fun _ _ _ h => (.typeError,h)))).1⟩
    · rintro ⟨h,attempt⟩
      exact ⟨h,fun calls => construct_run calls attempt⟩

theorem checked_iff : IteratorDraft.check properties p = true ↔ Tested properties p := by
  cases p with
  | metadata =>
    rw [IteratorDraft.check,Tested,Bool.and_eq_true,verifies_iff]
  | construct =>
    rw [tested_iff,IteratorDraft.check,IteratorDraft.Passed,Bool.not_eq_true']
    exact ⟨fun h => ⟨h,IteratorDraft.rejected⟩,And.left⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} :
    IteratorDraft.Pass properties strict src ↔
    Accepted sys w IteratorDraft.lexAll IteratorDraft.parse strict src (Tested properties) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl tested_iff.symm)

end JsProof.JSCert.Registered.IteratorProposal
