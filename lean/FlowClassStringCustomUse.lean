import FlowClassStringCustomGoal

/-! One VM execution spans member installation, conversion, construction and the final observation. Only the declaration choices can differ between two interpretations. -/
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

def program (a : Choices) (p : Program) : Task Unit :=
  (prepare a p).bind fun i =>
    .read fun f => heap.embed (consume f i p.goal)

def Trace (a : Choices) (p : Program) (u : World) :=
  ∃ ms, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program a p) start)
    (Flow.VM.start (.done ()) ⟨u,ms⟩)

theorem trace_iff {a p u} : Trace a p u ↔
    ∃ i f c t, Runs machine (prepare a p) start i f ∧
      StringHint.Applied (realm f.methods) f.heap true (binding i) (c,t) ∧ Observed f i p.goal u := by
  constructor
  · rintro ⟨_,trace⟩
    obtain ⟨i,f,first,rest⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    rw [Runs.read_iff,heap.frame] at rest
    obtain ⟨h,ran,eq⟩ := rest
    change Frame.mk h f.methods = _ at eq
    cases eq
    obtain ⟨c,t,called,seen⟩ := consume_iff.mp ran
    exact ⟨i,f,c,t,first,called,seen⟩
  rintro ⟨i,f,c,t,first,called,seen⟩
  exact ⟨f.methods,Flow.VM.execution_iff.mpr (.bind first
    (.read (heap.frame.mpr ⟨u,consume_iff.mpr ⟨c,t,called,seen⟩,rfl⟩)))⟩

theorem canonical_trace {p u} : Trace {} p u ↔ execute p = some u := by
  rw [trace_iff,execute]
  constructor
  · rintro ⟨i,f,c,t,first,ran,seen⟩
    exact Assign.bind_some_iff.mpr ⟨(i,f),canonical_prepare_iff.mp first,
      Assign.bind_some_iff.mpr ⟨(c,t),ran.run,(observed_iff ran).mpr seen⟩⟩
  intro ok
  obtain ⟨⟨i,f⟩,made,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨c,t⟩,ran,seen⟩ := Assign.bind_some_iff.mp next
  exact ⟨i,f,c,t,canonical_prepare_iff.mpr made,StringHint.applied ran,observed ran seen⟩

end JsProof.Test262.StringCustom.CustomFlow
