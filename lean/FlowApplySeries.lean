import FlowApplyPlan

/-! The next test uses the heap produced by the previous test. The rest
array comparison performs a second independent sequence of indexed reads. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ApplyComposition
open ApplyEffects
open Objects.FunctionDispatch.Effects (Method)
open Flow.ObjectEffect (require require_iff inspect inspect_iff)
open Flow.Observation (exit record)
open Objects.Assign (lengthKey)

variable {strict : Bool} {h s t : Store}

def trial (p : ThrowCase) : Script Unit :=
  .read fun h =>
    let (x,s) := p.value.setup h
    .write s (failure .reflect x p.expected)

theorem trials_iff {ps : List ThrowCase} :
    Flow.Runs (machine strict .bump) (Flow.Series.compile trial ps) h () t ↔
      AllRejected strict h ps t := by
  induction ps generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .done,fun proof => by cases proof; rfl⟩
  | cons p ps ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨mid,first,rest⟩
      rw [trial,Flow.Runs.read_iff] at first
      cases setup : p.value.setup h with
      | mk x u =>
        rw [setup] at first
        exact .next setup (failure_iff.mp (Flow.Runs.write_iff.mp first)) (ih.mp rest)
    · intro all
      cases all with
      | next setup first rest =>
        refine ⟨_,?_,ih.mpr rest⟩
        rw [trial,Flow.Runs.read_iff,setup]
        exact .write (failure_iff.mpr first)

def compare (result : Nat) (values : List V) : Script Unit :=
  .read fun h =>
    (expect (Flow.Forward.provide (Flow.Forward.Profile.reads ops) (some 64) result)
      (.normal values)).bind fun _ => inspect fun t => decide (t = h)

theorem comparison_iff {result : Nat} {values : List V} :
    Flow.Runs (machine strict .rest) (compare result values) h () t ↔
      Objects.FunctionDispatch.Effects.Collected ops h result 64 values h ∧ t = h := by
  rw [compare,Flow.Runs.read_iff,leaves_iff,expect_iff,
    Flow.Forward.Profile.Match.iff (Flow.Forward.Profile.provide ops result 64 h),
    Objects.FunctionDispatch.Effects.collected_iff]
  exact and_congr_left fun eq => by cases eq; rfl

def restored (p : RestCase) : Script Unit :=
  .read fun h =>
    match install p.source (closure h) with
    | none => .blocked "length accessor installation"
    | some o =>
      let (i,s) := before h p o
      .write s ((call .reflect (.primitive .null) (.object i)).bind fun
        | .ok (.object result) => compare result p.expected
        | _ => .blocked "missing rest array")

theorem compare_iff {i : Nat} {values : List V} :
    Flow.Runs (machine strict .rest)
      ((call .reflect (.primitive .null) (.object i)).bind fun
        | .ok (.object result) => compare result values
        | _ => .blocked "missing rest array") s () t ↔
      ∃ result, Returned strict .rest s (.primitive .null) i 64 (.object result) t ∧
        Objects.FunctionDispatch.Effects.Collected ops t result 64 values t := by
  rw [Flow.Runs.bind_iff]
  constructor
  · rintro ⟨r,u,ran,seen⟩
    cases r with
    | ok v =>
      cases v with
      | object result =>
        obtain ⟨eq,rfl⟩ := comparison_iff.mp seen
        exact ⟨result,normal_iff.mp (expect_iff.mpr ran),eq⟩
      | _ => cases seen
    | _ => cases seen
  · rintro ⟨result,ran,ok⟩
    exact ⟨.ok (.object result),t,expect_iff.mp (normal_iff.mpr ran),comparison_iff.mpr ⟨ok,rfl⟩⟩

theorem restored_iff {p : RestCase} :
    Flow.Runs (machine strict .rest) (restored p) h () t ↔ Restored strict h p t := by
  rw [restored,Flow.Runs.read_iff,Restored]
  constructor
  · intro ran
    cases made : install p.source (closure h) with
    | none => rw [made] at ran; cases ran
    | some o =>
      rw [made] at ran
      dsimp only at ran
      refine ⟨o,Objects.Properties.define_iff.mp made,?_⟩
      cases prep : before h p o with
      | mk id s =>
        rw [prep] at ran
        exact compare_iff.mp (Flow.Runs.write_iff.mp ran)
  · rintro ⟨o,applied,ok⟩
    have eq : install p.source (closure h) = some o := Objects.Properties.define_iff.mpr applied
    rw [eq]
    dsimp only
    cases prep : before h p o with
    | mk id s =>
      rw [prep] at ok
      exact .write (compare_iff.mpr ok)

theorem restorations_iff {ps : List RestCase} :
    Flow.Runs (machine strict .rest) (Flow.Series.compile restored ps) h () t ↔
      AllRestored strict h ps t := by
  induction ps generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .done,fun proof => by cases proof; rfl⟩
  | cons p ps ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨mid,first,rest⟩; exact .next (restored_iff.mp first) (ih.mp rest)
    · intro all
      cases all with
      | next first rest => exact ⟨_,restored_iff.mpr first,ih.mpr rest⟩

end JsProof.Test262.ApplyComposition
