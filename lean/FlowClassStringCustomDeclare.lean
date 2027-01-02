import FlowClassStringCustomChoice

/-! With no externally selected post-state the only transition is the ordinary paired allocation. With a witness, the checker recovers exactly the old declaration relation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCustom.CustomFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (V fire fires)
open StringOverride (Linked declare)
open StringOverride.OverrideFlow (allocate allocate_iff)
open StringFactory (keys)

def choose : Option Candidate → Flow.Linear.Code World (ObjectId × ObjectId)
  | none => allocate
  | some p => boundary p

theorem chosen {c h fn p t} (hit : Runs machine (choose c) h (fn,p) t) : Linked h fn p t := by
  cases c with
  | none => exact (StringOverride.OverrideFlow.allocated hit).1
  | some choice =>
    obtain ⟨ok,rfl,rfl,rfl⟩ := boundary_iff.mp hit
    exact ok

theorem select_iff {h fn p t} :
    (∃ c, Runs machine (choose c) h (fn,p) t) ↔ Linked h fn p t :=
  ⟨fun ⟨_,run⟩ => chosen run, fun decl =>
    ⟨some ⟨fn,p,t⟩,boundary_iff.mpr ⟨decl,rfl,rfl,rfl⟩⟩⟩

theorem default_iff {h fn p t} :
    Runs machine (choose none) h (fn,p) t ↔ declare h = (fn,p,t) := allocate_iff

abbrev Task := Flow.Linear.Code Frame

def heap : Flow.Linear.Cell Frame World where
  get f := f.heap
  put f h := ⟨h,f.methods⟩
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def issue (c : Option Candidate) : Task (ObjectId × ObjectId) := heap.embed (choose c)

theorem issue_iff {c f fn p u} : Runs machine (issue c) f (fn,p) u ↔
    ∃ t, Runs machine (choose c) f.heap (fn,p) t ∧ u = ⟨t,f.methods⟩ := by
  rw [issue,heap.frame]
  exact ⟨fun ⟨_,ok,eq⟩ => ⟨_,ok,eq.symm⟩,fun ⟨_,ok,eq⟩ => ⟨_,ok,eq.symm⟩⟩

end JsProof.Test262.StringCustom.CustomFlow
