import FlowAsyncElementsUpdates

/-! A string key uses the for-in probe, while a symbol uses its own
    enumerability bit. Both run the same get, temporary assignment,
    restoration and deletion sequence against the class store. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

open Classes.PropertyFlow (exercise helper_fits hostile)
variable {h t u : Store}

variable {k : Key} {i : ObjectId} {old test : Objects.Value} {visible : Bool}
  {p : Fields.Probe} {env : Fields.Env}

theorem exercised (ok : Fields.Tested hostile h i k old test visible u) :
    Runs machine (exercise i k test) h () t ↔ u = t := by
  obtain ⟨_,_,_,_,_,_,get,_,write,_,_,delete,_⟩ := ok
  have base := FunctionMetadataComposition.run_probe get write delete
  rw [exercise,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,ran,last⟩
    have same := base.deterministic (helper_fits.runs_iff.mp ran).1
    exact same.2.trans (Runs.done_iff.mp last).2
  · rintro rfl
    exact ⟨old,_,helper_fits.runs_iff.mpr ⟨base,rfl⟩,.done⟩

def probe (env : Fields.Env) (p : Fields.Probe) : ProgramStep Objects.Value :=
  fetch p.site.target.id fun i =>
    choose (p.site.label.resolve env) fun k =>
    fetch (fun s => s.node i) fun o =>
    choose (o.own k) fun
      | .data old true e true =>
        choose (Fields.trial p.expected old) fun v =>
          require (p.enumerable == e && p.matches env old) <|
          (exercise i k v).bind fun _ => .done old
      | _ => .blocked "unexpected field descriptor"

theorem probe_iff :
    Runs machine (probe env p) h old t ↔ p.Verified env h old t := by
  rw [probe,fetch,Runs.read_iff,choose_iff]
  constructor
  · rintro ⟨i,addr,run⟩
    obtain ⟨k,label,run⟩ := choose_iff.mp run
    rw [fetch,Runs.read_iff,choose_iff] at run
    obtain ⟨o,node,run⟩ := run
    obtain ⟨desc,own,run⟩ := choose_iff.mp run
    cases desc with
    | accessor => cases run
    | data v w e c =>
      cases w with
      | false => cases run
      | true =>
        cases c with
        | false => cases run
        | true =>
          obtain ⟨test,trial,run⟩ := choose_iff.mp run
          rw [require] at run
          split at run
          next valid =>
            rw [Bool.and_eq_true,beq_iff_eq] at valid
            obtain ⟨_,_,action,done⟩ := Runs.bind_iff.mp run
            cases done
            have outcome := (exercised (Fields.trip_tested hostile node own test)).mp action
            subst t
            refine ⟨i,k,test,addr,label,valid.2,trial,Fields.trial_different trial,rfl,?_⟩
            rw [valid.1]
            exact fun f => Fields.trip_tested f node own test
          · cases run
  · rintro ⟨i,k,test,addr,label,expected,trial,_,_,all⟩
    obtain ⟨o,_,_,_,node,own,_⟩ := all hostile
    refine ⟨i,addr,choose_iff.mpr ⟨k,label,.read (choose_iff.mpr
      ⟨o,node,choose_iff.mpr ⟨_,own,choose_iff.mpr ⟨_,trial,?_⟩⟩⟩)⟩⟩
    have checked := (Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr (Eq.refl p.enumerable),expected⟩
    rw [require,ite_eq_left checked]
    exact Runs.bind_iff.mpr ⟨(),_,(exercised (all hostile)).mpr rfl,.done⟩

theorem probe_exact : At (probe env p) h (p.run env h) := by
  intro v t
  rw [probe_iff]
  constructor
  · intro verified
    obtain ⟨i,k,test,addr,label,expected,trial,_,_,all⟩ := verified
    obtain ⟨o,_,_,_,node,own,_⟩ := all hostile
    have same := (exercised (Fields.trip_tested hostile node own test)).mp
      ((exercised (all hostile)).mpr rfl)
    unfold Fields.Probe.run
    apply following addr
    apply following label
    apply following node
    apply following own
    apply following trial
    have checked := (Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr (Eq.refl p.enumerable),expected⟩
    rw [ite_eq_left checked,same]
  · exact Fields.Probe.verified

end JsProof.Test262.AsyncElementsComposition
