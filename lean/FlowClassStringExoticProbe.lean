import FlowClassStringExoticIndex
import FlowClassStringLockedProbe

/-! String indices are enumerable, unlike the length property.
    Read the unit, try to overwrite it, compare the observed value with
    the trial and attempt to delete it, keeping the original heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringExotic.ExoticFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms fetch insist)
open Flow.OrdinaryAccess (get set)
open Flow.NoAccessors (forbid)
open BoxedBrand (Receiver Family State World initial freshId boxing)
open Values (Text Datum Number)
open PrimitiveHome (key)

def inspectUnit (name : Text) (u : Nat) : Code Unit :=
  let k := Key.string name
  (get silent freshId k (.object freshId) 1).bind fun result =>
  (expectTrue (decide (result = .normal (.primitive (.text [u]))))).bind fun _ =>
    (StringLocked.LockedFlow.attempt silent freshId k trial).bind fun _ =>
      (StringLocked.LockedFlow.remove false freshId k).bind fun deleted =>
        expectTrue (decide (deleted = .normal false))

theorem inspect_unit {s name u} (made : Created s) (seen : Probed s name u) :
    Runs machine (inspectUnit name u) (heap s) () (heap s) := by
  let k := Key.string name
  have read : Runs machine (get silent freshId k (.object freshId) 1) (heap s)
      (.normal (.primitive (.text [u]))) (heap s) :=
    Flow.NoAccessors.read_iff.mpr (fun call => seen.readable call _)
  have tried : Runs machine (set silent freshId k trial (.object freshId) 1)
      (heap s) (.normal false) (heap s) :=
    Flow.NoAccessors.write_iff.mpr (fun _ => ⟨_,.own made.lookup seen.found,.readonly⟩)
  have different : Properties.same (.primitive (.text [u])) trial = false := by
    apply Bool.eq_false_iff.mpr
    intro eq
    cases (Properties.same_iff ..).mp eq
  have probe : Runs machine (StringLocked.LockedFlow.attempt silent freshId k trial)
      (heap s) () (heap s) :=
    .bind tried (.bind read ((Confirms.test ..).run.mpr ⟨congrArg Bool.not different,rfl⟩))
  have removal : Runs machine (StringLocked.LockedFlow.remove false freshId k)
      (heap s) (.normal false) (heap s) := by
    rw [Flow.Linear.runs_iff,StringLocked.LockedFlow.remove_effect,
      Deletion.remove_iff.mpr (.locked made.lookup seen.found rfl)]
    rfl
  exact .bind read (.bind ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)
    (.bind probe (.bind removal ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩))))

def validate (p : Setup) (name : Text) (w e c : Bool) : Code Unit :=
  (expectTrue (decide (p.construct = true ∧ p.write.isNone = true ∧
      w = false ∧ e = true ∧ c = false))).bind fun _ =>
    fetch (probeUnit p.text name) (inspectUnit name)

theorem validate_iff {p : Setup} {name w e c t} (made : Created p.text) (stored : p.Stored) :
    Runs machine (validate p name w e c) p.after () t ↔
      (Assertion.verify name w e c).Observed p ∧ t = p.after := by
  rw [validate,Assertion.Observed,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,check,last⟩
    obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp check
    obtain ⟨obj,empty,nw,en,nc⟩ := of_decide_eq_true yes
    have eq := (original_iff made stored).mpr empty
    cases unit : probeUnit p.text name with
    | none => rw [unit] at last; cases last
    | some u =>
      have checked := (index_iff made).mp unit
      rw [unit,eq] at last
      have same := congrArg Prod.snd (Option.some.inj
        ((Flow.Linear.runs_iff.mp last).symm.trans (Flow.Linear.runs_iff.mp (inspect_unit made checked))))
      exact ⟨⟨obj,eq,nw,en,nc,u,checked⟩,same.trans eq.symm⟩
  rintro ⟨⟨obj,eq,nw,en,nc,u,checked⟩,rfl⟩
  refine ⟨_,_,(Confirms.test ..).run.mpr ⟨decide_eq_true
    ⟨obj,(original_iff made stored).mp eq,nw,en,nc⟩,rfl⟩,?_⟩
  rw [(index_iff made).mpr checked,eq]
  exact inspect_unit made checked

end JsProof.Test262.StringExotic.ExoticFlow
