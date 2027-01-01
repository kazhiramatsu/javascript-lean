import FlowClassPrivateFieldsHolder
import Test262ClassPrivateFieldsKey

/-! Allocate the Script this value, then link the class and record an
    optional earlier private element without installing any instance slot. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateFields.FieldFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open Classes (Address)
open Flow.ObjectEffect (normal normal_iff)

variable {h t : World} {a : Address}

def prior (p : Early) (layout : Classes.Layout) :=
  if p.before then add layout p.member.item else .done layout

theorem prior_iff (p : Early) (layout : Classes.Layout) :
    Flow.Effect.Implements machine (prior p layout)
      (fun h => if p.before then layout.add h p.member.item else some (layout,h)) := by
  rw [prior]
  cases p.before
  · exact Flow.Effect.Implements.done _
  · exact add_iff ..

def prepare (p : Early) : ProgramStep ObjectId :=
  (allocate {}).bind fun _ =>
  (connect none).bind fun cls =>
  (prior p cls).bind fun _ => .done cls.ctor

private theorem prepare_eq (p : Early) : p.prepare = (do
    let (layout,h) ← Classes.links realm none
    let entry := if p.before then layout.add h p.member.item else some (layout,h)
    let (_,t) ← entry
    pure (layout.ctor,t)) := by
  unfold Early.prepare
  cases p.before <;> rfl

theorem prepare_iff {p : Early} {owner} :
    Flow.Runs machine (prepare p) ClassPrivateBase.standard owner t ↔
      p.prepare = some (owner,t) := by
  rw [prepare_eq,prepare,allocate,allocate_step,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,built,more⟩
    obtain ⟨_,_,listed,last⟩ := Flow.Runs.bind_iff.mp more
    cases last
    exact GeneratorMeta.repack ((connect_iff _).mp built)
      (GeneratorMeta.repack ((prior_iff ..).mp listed) rfl)
  · intro started
    obtain ⟨⟨_,_⟩,built,more⟩ := GeneratorMeta.unpack started
    obtain ⟨⟨_,_⟩,listed,last⟩ := GeneratorMeta.unpack more
    cases last
    exact ⟨_,_,(connect_iff _).mpr built,Flow.Runs.bind_iff.mpr
      ⟨_,_,(prior_iff ..).mpr listed,.done ..⟩⟩

end JsProof.Test262.ClassPrivateFields.FieldFlow
