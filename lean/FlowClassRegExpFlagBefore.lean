import FlowClassRegExpFlagProbes
import FlowClassLinearLift

/-! Reconcile the complete sequence of assertions with the unchanged
    descriptor snapshot. The next phase starts at that exact heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlagProperty.FlagFlow
open Objects
open Values (Datum Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence closed closed_iff)
open IntrinsicOwn (Part)
open StringFlags (prototype origin)
open Flow.Linear (Confirms expectTrue)

def probes (id : ObjectId) (xs : List Probe) := Flow.Series.compile (probeAt id) xs

theorem probes_iff (s : Site) {xs t} :
    Runs machine (probes s.recordId xs) s.result () t ↔
      BigIntMethod.Visits (Probe.Holds s) xs ∧ s.result = t := by
  unfold probes
  induction xs with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => ⟨.nil,eq⟩,And.right⟩
  | cons p ps ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,first,rest⟩
      obtain ⟨ok,rfl⟩ := (probe_iff s).mp first
      obtain ⟨tail,eq⟩ := ih.mp rest
      exact ⟨.cons ok tail,eq⟩
    rintro ⟨proof,eq⟩
    cases proof with
    | cons first rest =>
      exact ⟨_,(probe_iff s).mpr ⟨first,rfl⟩,ih.mpr ⟨rest,eq⟩⟩

def beforeHelper (s : Site) (xs : List Probe) : Code Unit :=
  (capture s).bind fun (id,_) => probes id xs

theorem beforeHelper_iff (s : Site) {xs t} :
    Runs machine (beforeHelper s xs) s.initial () t ↔ Before s xs ∧ s.result = t := by
  rw [beforeHelper,Runs.bind_iff]
  constructor
  · rintro ⟨pair,u,first,go⟩
    obtain ⟨rfl,rfl⟩ := (capture_iff s).mp first
    obtain ⟨tested,eq⟩ := (probes_iff s).mp go
    exact ⟨⟨snapshot_iff s |>.mp first,tested⟩,eq⟩
  rintro ⟨⟨snap,tested⟩,eq⟩
  exact ⟨_,_,(snapshot_iff s).mpr snap,(probes_iff s).mpr ⟨tested,eq⟩⟩

theorem continue_iff {Q R : Type} {sys : Flow.System (Heap Unit) Q R}
    (s : Site) {xs t} {next : Flow.Plan (Heap Unit) Q R Unit} :
    Runs sys ((Flow.Linear.inject (beforeHelper s xs)).bind fun _ => next) s.initial () t ↔
      Before s xs ∧ Runs sys next s.result () t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,u,first,rest⟩
    obtain ⟨valid,rfl⟩ := (beforeHelper_iff s).mp (Flow.Linear.inject_iff.mp first)
    exact ⟨valid,rest⟩
  rintro ⟨valid,rest⟩
  exact ⟨(),s.result,Flow.Linear.inject_iff.mpr ((beforeHelper_iff s).mpr ⟨valid,rfl⟩),rest⟩

end JsProof.Test262.RegexpFlagProperty.FlagFlow
