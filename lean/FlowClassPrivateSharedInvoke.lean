import FlowClassPrivateExercise
import FlowClassGenerator
import Test262ClassPrivateSharedInvoke

/-! Sharing a method does not share suspended executions. Every generator
    call allocates a fresh activation and resumes it on its own receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateShared.SharedFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open ClassPrivateMembers (Observed)
open ClassPrivateMembers.MemberFlow (visible visible_iff publicRead public_iff)
open Flow (Runs)
open Flow.ObjectEffect (normal normal_iff)
open ClassPrivateMembers.MemberFlow (ask ask_iff)
open Classes.Generators

variable {site : Site} {h t : World} {i : ObjectId} {d want done : Datum}

def closure (site : Site) (d : Datum) : ProgramStep Unit :=
  fetch (fun h => Classes.lookup site.fn h.extra.functions) fun c =>
  if c.owner = site.owner ∧ c.body = returned d then .done ()
  else .blocked "wrong private function"

theorem closure_iff (site d) : Claim (closure site d) (fun h =>
    Classes.lookup site.fn h.extra.functions = some ⟨site.owner,returned d⟩) := by
  intro h t
  rw [closure,fetch_iff]
  constructor
  · rintro ⟨⟨owner,b⟩,found,last⟩
    split at last
    · rename_i ok
      change owner = site.owner ∧ b = returned d at ok
      obtain ⟨rfl,rfl⟩ := ok
      cases last
      exact ⟨found,rfl⟩
    · cases last
  · rintro ⟨found,rfl⟩
    exact ⟨_,found,by rw [ite_eq_left ⟨rfl,rfl⟩];exact .done ..⟩

def invoke (site : Site) (i : ObjectId) (d want : Datum) : ProgramStep Unit :=
  (closure site d).bind fun _ =>
  ask (send 4 site.fn i .undef) want

theorem invoke_iff : Runs machine (invoke site i d want) h () t ↔ Ordinary site h d want t := by
  rw [invoke,claim_bind (closure_iff ..),ask_iff,calls 4 _ _ _]
  constructor
  · rintro ⟨found,ran⟩
    cases Option.some.inj ((immediate found i).symm.trans ran)
    exact ⟨found,rfl,rfl⟩
  · rintro ⟨found,rfl,rfl⟩
    exact ⟨found,immediate found i⟩

def iteration (site : Site) (i : ObjectId) (d want done : Datum) : ProgramStep Unit :=
  (witness fun h => Classes.lookup site.fn h.extra.generators =
    some (site.owner,generated d)).bind fun _ =>
  (.action (fun h => some (allocate h (activation site i d)))
    "allocate generator" : ProgramStep ObjectId).bind fun id =>
  normal (resumeAt 4 id) fun reply =>
    both (expect reply.value want) (expect (.flag reply.done : Datum) done)

theorem iteration_iff :
    Runs machine (iteration site i d want done) h () t ↔ Iterated site h i d want done t := by
  rw [iteration,claim_bind (witness_iff _),allocate_step,normal_iff]
  have step := (transition_order site h i d).2.2.1
  constructor
  · rintro ⟨found,reply,_,ran,last⟩
    have applied := (resume_at ..).mp ran
    cases Option.some.inj (step.symm.trans applied)
    obtain ⟨⟨⟩,_,v,w⟩ := Runs.bind_iff.mp last
    obtain ⟨first,rfl⟩ := expect_iff.mp v
    obtain ⟨second,rfl⟩ := expect_iff.mp w
    exact ⟨found,first,second,rfl⟩
  · rintro ⟨found,rfl,rfl,rfl⟩
    exact ⟨found,_,_,(resume_at ..).mpr step,Runs.bind_iff.mpr
      ⟨(),_,expect_iff.mpr ⟨rfl,rfl⟩,expect_iff.mpr ⟨rfl,rfl⟩⟩⟩


end JsProof.Test262.ClassPrivateShared.SharedFlow
