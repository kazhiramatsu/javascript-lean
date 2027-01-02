import JModelImmutableCopyCell

/-!
The schedule lists every maker and requested length in order. Each row
starts with fresh buffers. Its own independent snapshot and transfer are
required for both byte orders and checked on every permitted result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableCopyFile
open Test262 Test262.BufferCopy Objects Objects.Buffers Objects.Buffers.Lock
open Objects.Buffers.Move Objects.DataViews
open AsyncMachine (Ends)
open Flow.Linear (Code)
open ImmutableCopyCell

variable {p : BufferCopy.Program} {rs : List Row} {strict : Bool}

def Schedule (p : BufferCopy.Program) : List Row → Prop
  | [] => True
  | r :: rest => Trial p r ∧ Schedule p rest

theorem schedule_iff : Schedule p rs ↔ Visits p rs := by
  induction rs with
  | nil => exact ⟨fun _ => .done,fun _ => trivial⟩
  | cons r rs ih =>
    constructor
    · rintro ⟨trial,rest⟩
      exact .step (trial_iff.mp trial) (ih.mp rest)
    · intro visited
      cases visited with
      | step one rest => exact ⟨trial_iff.mpr one,ih.mpr rest⟩

def Evidence (p : BufferCopy.Program) :=
  Sized p.n ∧ (0 < p.inputs.length ∧ p.inputs.length < 2^32) ∧ Schedule p p.schedule

theorem evidence_iff : Evidence p ↔ ∃ rs, BufferCopy.Runs strict p rs := by
  constructor
  · rintro ⟨size,inputs,schedule⟩
    exact ⟨p.schedule,size,inputs,rfl,schedule_iff.mp schedule⟩
  · rintro ⟨rs,done⟩
    exact ⟨done.sized,done.length,schedule_iff.mpr (done.order ▸ done.steps)⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {src : String} :
    BufferCopy.Pass strict src ↔ Accepted sys s BufferCopy.lex BufferCopy.parse
      strict src Evidence := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,rs,l,r,d⟩
    exact ⟨ts,p,l,r,(evidence_iff (strict := strict)).mpr ⟨rs,d⟩⟩
  · rintro ⟨ts,p,l,r,e⟩
    obtain ⟨rs,done⟩ := (evidence_iff (strict := strict)).mp e
    exact ⟨ts,p,rs,l,r,done⟩

theorem all_bytes (h : Evidence p) (r : Row) (inside : r ∈ p.schedule) (le : Bool) :
    ∃ written saved after old target, ImmutableCopyCell.Step p r le written saved after old target ∧
      Verified p.large p.n r.arg le after old target ∧
      ∀ i, i < r.arg.getD p.n →
        after 2 i = if i < p.n then saved 0 i else 0 := by
  have row := trial_iff.mpr ((schedule_iff.mp h.2.2).checked inside)
  obtain ⟨written,saved,after,old,target,step⟩ := row.2.1 le
  exact ⟨_,_,_,_,_,step,row.2.2 _ _ _ _ _ _ step,fun _ => ImmutableCopyBytes.byte step.copied⟩

end JsProof.JSCert.Registered.ImmutableCopyFile
