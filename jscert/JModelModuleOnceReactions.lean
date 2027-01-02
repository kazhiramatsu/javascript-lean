import JModelModuleLogic
import JModelModuleOnceTurns

/-!
Each lane starts the async handler, adopts its promise, resumes two
separate awaits, forwards the result and conditionally notifies the
observer. The first await can be settled before or after adoption.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.OnceReactions

attribute [local congr] ModuleLogic.witness
open Test262 Test262.DynamicOnce
open OnceTurns (step_iff Paired)
variable {observe early passed : Bool} {s : Schedule} {b : Batch} {r : DynamicOnce.Report}

def Adopted (i : Nat) (early : Bool) (s t : Engine) :=
  if early then ∃ mid, OnceTurns.Settle (i+1) s mid ∧ OnceTurns.Step adopt mid t
  else ∃ mid, OnceTurns.Step adopt s mid ∧ OnceTurns.Settle (i+1) mid t

theorem adopted_iff {i s t} : Adopted i early s t ↔ waiting i early s = some t := by
  rw [Adopted,waiting]
  split <;> simp only [OnceTurns.Settle,step_iff] <;> exact Objects.Assign.bind_some_iff.symm

def Continued (observe early passed : Bool) (b : Batch) (r : DynamicOnce.Report) :=
  ∃ l w u v t, launch b = some l ∧ Adopted (inner observe) early l w ∧
    OnceTurns.Step resumeFirst w u ∧ OnceTurns.Step (fun e => resumeSecond (inner observe) e passed) u v ∧
    OnceTurns.Step (forward (inner observe)) v t ∧ finish observe t = some r

theorem continued_iff : Continued observe early passed b r ↔
    DynamicOnce.proceed observe early passed b = some r := by
  simp only [Continued,adopted_iff,step_iff,DynamicOnce.proceed]
  constructor
  · rintro ⟨l,w,u,v,t,a,b,c,d,e,f⟩
    exact Objects.Assign.bind_some_iff.mpr ⟨_,a,Objects.Assign.bind_some_iff.mpr
      ⟨_,b,Objects.Assign.bind_some_iff.mpr ⟨_,c,Objects.Assign.bind_some_iff.mpr
        ⟨_,d,Objects.Assign.bind_some_iff.mpr ⟨_,e,f⟩⟩⟩⟩⟩
  · intro h
    obtain ⟨l,a,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨w,b,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨u,c,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨v,d,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨t,e,f⟩ := Objects.Assign.bind_some_iff.mp h
    exact ⟨l,w,u,v,t,a,b,c,d,e,f⟩

def Sequence (observe passed : Bool) (s : Schedule) (r : DynamicOnce.Report) :=
  ∃ b, Paired observe s.reverse s.together b ∧ Continued observe s.early passed b r

theorem sequence_iff : Sequence observe passed s r ↔ Lane observe passed s r := by
  constructor
  · rintro ⟨b,first,last⟩
    have loaded := OnceTurns.paired_iff.mp first
    have done := continued_iff.mp last
    obtain ⟨u,eq,seen⟩ := reported (s := s) loaded passed
    cases Option.some.inj (eq.symm.trans done)
    exact ⟨⟨b,loaded,OnceTurns.slots first,paused (s := s) loaded,done⟩,seen⟩
  · intro h
    obtain ⟨b,ready,_,_,done⟩ := h.phases
    exact ⟨b,OnceTurns.paired_iff.mpr ready,continued_iff.mpr done⟩

theorem unique {r'} (h : Sequence observe passed s r) (g : Sequence observe passed s r') :
    r = r' := (sequence_iff.mp h).unique (sequence_iff.mp g)

theorem unobserved_failure (bad : Sequence false false s r) :
    r.notices = [] ∧ r.state.unhandled = [5] := (sequence_iff.mp bad).unhandled

end JsProof.JSCert.Registered.OnceReactions
