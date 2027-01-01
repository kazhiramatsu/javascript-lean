import FlowBufferSlotsGroup

/-!
The returned slots belong to the same allocation as both observations.
When the second observation is present, the limit survives detachment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferSlotsComposition
open Values Objects Objects.Buffers Flow.Linear BufferSlots
open DataViewFlow (Trace)
variable {g : Group} {gs rest : List Group} {k : Accessor} {s t : Slots}
  {q : Family} {ty strict withHelper : Bool} {p : BufferSlots.Program} {r : Record}


def probes (g : Group) : Code Slots (Nat × Nat) :=
  (report g.access g.before).bind fun first =>
  (host g.after).bind fun releases =>
  (report g.access g.after).bind fun last => .done (first + last,releases)

theorem probes_iff {counts : Nat × Nat} :
    Trace (probes g) s counts t ↔ Observes g.access s g.before ∧ transition s g.after = some t ∧
      Observes g.access t g.after ∧ counts = (g.probes,amount g.after) := by
  rw [Trace,Flow.VM.execution_iff,probes,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨n,_,before,tail⟩
    obtain ⟨got,rfl,rfl⟩ := report_iff.mp (Flow.VM.execution_iff.mpr before)
    obtain ⟨_,u,action,tail⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨off,rfl⟩ := host_iff.mp (Flow.VM.execution_iff.mpr action)
    obtain ⟨_,_,after,done⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨read,rfl,rfl⟩ := report_iff.mp (Flow.VM.execution_iff.mpr after)
    cases done
    exact ⟨got,off,read,rfl⟩
  · rintro ⟨got,off,read,rfl⟩
    exact ⟨_,_,Flow.VM.execution_iff.mp (report_iff.mpr ⟨got,rfl,rfl⟩),Flow.Runs.bind_iff.mpr
      ⟨_,_,Flow.VM.execution_iff.mp (host_iff.mpr ⟨off,rfl⟩),Flow.Runs.bind_iff.mpr
        ⟨_,_,Flow.VM.execution_iff.mp (report_iff.mpr ⟨read,rfl,rfl⟩),.done⟩⟩⟩

abbrev Receipt := (Nat × Nat) × Slots

def binding (g : Group) : Code Unit Receipt :=
  fetch (Slots.create g.access.shared g.size g.maximum) fun b => isolate b (probes g)

theorem binding_iff {counts : Nat × Nat} :
    Trace (binding g) () (counts,t) () ↔ Exercised g t ∧ counts = (g.probes,amount g.after) := by
  unfold Exercised Group.creates
  rw [Trace,Flow.VM.execution_iff,binding]
  cases Slots.create g.access.shared g.size g.maximum with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨⟨_,bad,_⟩,_⟩;cases bad
  | some b =>
    rw [fetch,isolate_iff,and_iff_left rfl]
    constructor
    · intro run
      obtain ⟨before,off,after,eq⟩ := probes_iff.mp (Flow.VM.execution_iff.mpr run)
      exact ⟨⟨_,rfl,before,off,after⟩,eq⟩
    · rintro ⟨⟨_,eq,before,off,after⟩,count⟩
      cases eq
      exact Flow.VM.execution_iff.mp (probes_iff.mpr ⟨before,off,after,count⟩)

theorem detached {d : Datum} {counts : Nat × Nat} (after : g.after = some d)
    (run : Trace (binding g) () (counts,t) ()) :
    counts.2 = 1 ∧ ∃ b, g.creates = some b ∧ b.Valid ∧ b.detach = some t ∧
      t.limit = b.limit ∧ t.size = 0 ∧ t.ceiling = 0 ∧ b.isShared = false ∧
      inspect g.access (some t) = .normal (.primitive d) := by
  obtain ⟨done,rfl⟩ := binding_iff.mp run
  exact ⟨by rw [after];rfl,done.after after⟩

end JsProof.Test262.BufferSlotsComposition
