import FlowClassStringCustomCanonical

/-! Compose creation with subsequent assignments on the new value. The empty choices record describes the executable path in both phases. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCustom.CustomFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (V fire fires)
open StringOverride (Declared declare)
open StringOverride.OverrideFlow (allocate allocate_iff)
open StringFactory (keys)

structure Choices where
  base : Layout := {}
  updates : List Candidate := []

def start := fresh StringOverride.initial

def prepare (a : Choices) (p : Program) : Task ObjectId :=
  (build a.base p.base).bind fun i =>
  (members .assignment i p.writes a.updates).bind fun _ => .done i

theorem prepare_iff {p i f} :
    Runs machine (prepare {} p) start i f ↔
    ∃ g, Created StringOverride.initial p.base i g ∧ Installed .assignment i g p.writes f := by
  constructor
  · intro ran
    obtain ⟨_,g,first,next⟩ := Runs.bind_iff.mp ran
    obtain ⟨_,_,after,done⟩ := Runs.bind_iff.mp next
    cases done
    exact ⟨g,build_iff.mp first,members_iff.mp after⟩
  rintro ⟨g,made,updated⟩
  exact .bind (build_iff.mpr made) (.bind (members_iff.mpr updated) .done)

theorem canonical_prepare_iff {p i f} :
    Runs machine (prepare {} p) start i f ↔ setup p.base p.writes = some (i,f) := by
  rw [prepare,Runs.bind_iff,setup]
  constructor
  · rintro ⟨_,g,first,next⟩
    obtain ⟨_,_,after,done⟩ := Runs.bind_iff.mp next
    cases done
    exact Assign.bind_some_iff.mpr ⟨(i,g),canonical_build_iff.mp first,
      Assign.bind_some_iff.mpr ⟨f,canonical_members_iff.mp after,rfl⟩⟩
  intro ok
  obtain ⟨⟨_,g⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,writes,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨_,g,canonical_build_iff.mpr made,.bind (canonical_members_iff.mpr writes) .done⟩

end JsProof.Test262.StringCustom.CustomFlow
