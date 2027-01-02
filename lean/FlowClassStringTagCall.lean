import FlowClassStringTagMethods

/-! The same cached template and its heap enter the tag. The raw algorithm's successful frame law returns the identical heap. The registry survives all raw reads. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringRawTag.TagFlow
open Objects
open Flow (Runs)
open Flow.Linear (Code effect sequence machine fetch insist Cell expectTrue Confirms)
open TemplateValues (Literal)
open TemplateValues
open PrimitiveHome (key)

def application (i : ObjectId) (x : Example) : Code Template.State Unit :=
  (heap.embed (Flow.RawSchedule.invoke methods (.object i) x.literal.arguments 64)).bind fun result =>
    expectTrue (decide (result = .normal x.expected))

theorem application_iff {i x t u} :
    Runs machine (application i x) t () u ↔
      (∃ work, Objects.StringRaw.Executes ops t.heap (.object i) x.literal.arguments
        (.normal x.expected,t.heap) work ∧ work ≤ 64) ∧ u = t := by
  rw [application,Runs.bind_iff]
  constructor
  · rintro ⟨out,after,run,test⟩
    obtain ⟨eq,last⟩ := (Confirms.test ..).run.mp test
    cases of_decide_eq_true eq
    obtain ⟨h,invoke,same⟩ := heap.frame.mp run
    obtain ⟨work,exec,limit⟩ := (Flow.RawSchedule.executed models).mp invoke
    have unchanged := raw_frame exec
    cases unchanged
    exact ⟨⟨work,exec,limit⟩,last.trans (same.symm.trans (heap.untouched t))⟩
  rintro ⟨done,rfl⟩
  exact ⟨_,_,heap.frame.mpr ⟨_,(Flow.RawSchedule.executed models).mpr done,rfl⟩,
    (Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def callPlan (n : Nat) (x : Example) : Code Template.State Unit :=
  resolve.bind fun _ => (TemplateFlow.request (site n) 1 x.literal.parts).bind fun i =>
    application i x

theorem call_iff {w n x t} (valid : Ready w n) :
    Runs machine (callPlan n x) w () t ↔ Called w n x t := by
  rw [callPlan,Runs.bind_iff]
  constructor
  · rintro ⟨_,a,look,next⟩
    have eq := Option.some.inj ((Flow.Linear.runs_iff.mp look).symm.trans
      (Flow.Linear.runs_iff.mp (resolved valid)))
    have same : a = w := congrArg Prod.snd eq
    cases same
    obtain ⟨i,u,step,body⟩ := Runs.bind_iff.mp next
    obtain ⟨⟨work,exec,limit⟩,rfl⟩ := application_iff.mp body
    exact ⟨valid.selected,i,work,captured valid
      ((TemplateFlow.request_iff valid.valid).mp step),exec,limit⟩
  rintro ⟨_,i,work,witness,exec,limit⟩
  exact ⟨_,_,resolved valid,Runs.bind_iff.mpr ⟨_,_,(TemplateFlow.request_iff valid.valid).mpr
    witness.requested,application_iff.mpr ⟨⟨work,exec,limit⟩,rfl⟩⟩⟩

theorem after {w n x t} (valid : Ready w n) (called : Called w n x t) :
    Ready t (n+1) := by
  obtain ⟨_,_,_,capture,_⟩ := called
  exact valid.next capture.requested

end JsProof.Test262.StringRawTag.TagFlow
