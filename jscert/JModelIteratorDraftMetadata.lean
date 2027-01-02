import JModelGeneratorProbe
import Test262IteratorDraft

/-!
Check iterator method identity in the proposal realm before the descriptor helper mutates its target. Retain both the descriptor and the post-helper world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorProposal
open Test262 Objects AsyncMachine
open GeneratorMeta (V Store key Probe)
open IteratorDraft (Method graph realm Attempt cursor created)
open Flow.Linear (Code effect fetch insist trace_iff)

def metadata (m : Method) (field : Option Values.Text) (q : Probe) :
    Code GeneratorMeta.World Descriptor :=
  .read fun h => insist (decide (h.data m.owner (key m.key) = some (.object m.id))) <|
    let atField := IteratorDraft.inspected m field
    GeneratorMetaComposition.probe atField.1 atField.2 q

theorem allowed (m : Method) (field : Option Values.Text) :
    graph.role (IteratorDraft.inspected m field).1 ≠ .names := by
  cases m <;> cases field <;> intro h <;> cases h

variable {m : Method} {field : Option Values.Text} {q : Probe} {d : Descriptor}
  {t : GeneratorMeta.World}

theorem metadata_iff : Ends (metadata m field q) graph d t ↔
    IteratorDraft.Installed m ∧
    GeneratorMeta.Probed graph (IteratorDraft.inspected m field).1
      (IteratorDraft.inspected m field).2 q d t ∧
    (field = none → d = .data (.object m.id) true false true) := by
  rw [metadata,relation,Flow.Runs.read_iff,← relation,checked,
    GeneratorProbe.probe_iff (allowed _ _)]
  constructor
  · rintro ⟨_,ok⟩
    refine ⟨IteratorDraft.installed _,ok,?_⟩
    intro empty
    cases empty
    exact IteratorDraft.method_descriptor (m:=m) (q:=q) (t:=t) ok
  · exact fun h => ⟨decide_eq_true h.1.2.1,h.2.1⟩

theorem available {A : Type} {op : Option A} :
    op.isSome = true ↔ ∃ x, op = some x := by
  cases op with
  | some x => exact ⟨fun _ => ⟨x,rfl⟩,fun _ => rfl⟩
  | none => exact ⟨fun h => (by cases h),fun ⟨_,h⟩ => (by cases h)⟩

theorem verifies_iff : IteratorDraft.verifies m field q = true ↔
    ∃ d t, Ends (metadata m field q) graph d t := by
  rw [IteratorDraft.verifies,available]
  constructor
  · rintro ⟨⟨d,t⟩,ran⟩
    refine ⟨d,t,metadata_iff.mpr ⟨IteratorDraft.installed _,GeneratorMeta.probed ran,?_⟩⟩
    intro empty
    cases empty
    exact IteratorDraft.method_descriptor (m:=m) (q:=q) (t:=t) (GeneratorMeta.probed ran)
  · rintro ⟨d,t,ok⟩
    exact ⟨_,GeneratorProbe.replay (allowed m field) (metadata_iff.mp ok).2.1⟩

end JsProof.JSCert.Registered.IteratorProposal
