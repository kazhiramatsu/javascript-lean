import Test262AsyncGeneratorDrainStep

/-!
The machine represents a single list of pending requests. Every
accepted event induces a rule on that list. Both sides allow arbitrary
reentry while resolving the head or waiting for the subscribed job.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorDrain
open Async (Outcome unitResult)

open AsyncGeneratorRequests (Record)

theorem sound {s event t rs} (valid : State.Valid s) (h : step s event = some (t,rs)) :
    t.Valid ∧ Turn s.view event t.view rs := by
  obtain ⟨q,sub⟩ := s
  cases q with
  | idle =>
    have eq : sub = none := valid rfl
    subst sub
    cases event with
    | call r =>
      obtain ⟨t₀,xs,run⟩ := view (runDrain [r] [] [])
      change some (runDrain [r] [] []) = _ at h
      rw [run] at h
      cases h
      obtain ⟨empty,out,rfl,step⟩ := runDrain_spec run
      refine ⟨fun _ => empty,?_⟩
      unfold State.view
      rw [empty]
      exact .idle step
    | _ => cases h
  | waiting i v front rear =>
    cases event with
    | call r =>
      cases h
      refine ⟨(fun bad => by cases bad),?_⟩
      dsimp only [State.view,Queue.contents]
      rw [List.reverse_cons,← List.append_assoc]
      exact .queue
    | register j p =>
      unfold step at h
      dsimp only at h
      obtain ⟨_,ok,post⟩ := AsyncEdge.bind_some h
      obtain ⟨same,free⟩ := AsyncEdge.guard_true ok
      change sub = none at free
      subst sub
      subst j
      cases post
      exact ⟨(fun bad => by cases bad),.subscribe⟩
    | abrupt j e =>
      unfold step at h
      dsimp only at h
      obtain ⟨_,ok,post⟩ := AsyncEdge.bind_some h
      obtain ⟨same,free⟩ := AsyncEdge.guard_true ok
      change sub = none at free
      subst sub
      subst j
      have run := Option.some.inj post
      obtain ⟨empty,out,rfl,k⟩ := runDrain_spec run
      refine ⟨fun _ => empty,?_⟩
      unfold State.view
      rw [empty]
      exact .abrupt k
    | resume j p r =>
      unfold step at h
      dsimp only at h
      obtain ⟨_,ok,post⟩ := AsyncEdge.bind_some h
      obtain ⟨same,ready⟩ := AsyncEdge.guard_true ok
      change sub = some p at ready
      subst sub
      subst j
      have run := Option.some.inj post
      obtain ⟨empty,out,rfl,k⟩ := runDrain_spec run
      refine ⟨fun _ => empty,?_⟩
      unfold State.view
      rw [empty]
      exact .resume k

end JsProof.Test262.AsyncGeneratorDrain
