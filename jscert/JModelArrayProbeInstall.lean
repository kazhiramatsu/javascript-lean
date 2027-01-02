import JModelArrayProbeQuery

/-! Commit the species assignment only after the declarations have
run. Look up the assigned reference on that heap, requiring identity
with the intrinsic examined in the earlier helper call. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayProbeVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence require require_iff)
open Test262.SpeciesProbes (Realm V Action Native Reference initial Invalid)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)
variable {p : SpeciesProbes.Program} {h t u : Realm}

open Test262.SpeciesScripts.SpeciesFlow (stmt path_iff own own_effect)
open Test262.SpeciesProbes (Assigned)

def holder (name : String) : Code ObjectId :=
  .read fun h => fetch (SpeciesScripts.Reference.resolve h (.ctor name)) .done

theorem holder_iff {name : String} {i : Nat} :
    Runs machine (holder name) h i t ↔
    SpeciesScripts.Reference.resolve h (.ctor name) = some i ∧ h = t := by
  rw [holder,Runs.read_iff]
  cases SpeciesScripts.Reference.resolve h (.ctor name) with
  | none => exact ⟨fun no => (by cases no),fun bad => by cases bad.1⟩
  | some id =>
    rw [fetch,Runs.done_iff]
    exact ⟨fun ⟨rfl,eq⟩ => ⟨rfl,eq⟩,fun ⟨yes,eq⟩ => ⟨Option.some.inj yes,eq⟩⟩

theorem own_iff {i k v} : Runs machine (own i k v) h () t ↔ SpeciesScripts.own h i k v = some t := by
  rw [Flow.Linear.runs_iff,own_effect]
  cases SpeciesScripts.own h i k v <;> constructor <;> intro e <;> cases e <;> rfl

def install (p : SpeciesProbes.Program) : Code Unit :=
  (Flow.Series.compile stmt p.declarations).bind fun _ =>
  (holder p.source).bind fun ctor =>
  (resolve p.assigned).bind fun i =>
  require (i = p.queried.native.id) (own ctor ArraySpecies.speciesKey (.object i))

theorem install_iff : Runs machine (install p) initial () h ↔ Assigned p h := by
  rw [install,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,t,declared,main⟩
    obtain ⟨ctor,u,base,rest⟩ := Runs.bind_iff.mp main
    obtain ⟨found,rfl⟩ := holder_iff.mp base
    obtain ⟨i,v,ref,publish⟩ := Runs.bind_iff.mp rest
    obtain ⟨seen,rfl⟩ := resolve_iff.mp ref
    obtain ⟨eq,write⟩ := require_iff.mp publish
    subst i
    exact ⟨t,ctor,path_iff.mp (Flow.VM.execution_iff.mpr declared),found,seen,own_iff.mp write⟩
  · rintro ⟨t,ctor,declared,found,seen,write⟩
    exact ⟨(),t,Flow.VM.execution_iff.mp (path_iff.mpr declared),
      Runs.bind_iff.mpr ⟨_,_,holder_iff.mpr ⟨found,rfl⟩,
        Runs.bind_iff.mpr ⟨_,_,resolve_iff.mpr ⟨seen,rfl⟩,require_iff.mpr ⟨rfl,own_iff.mpr write⟩⟩⟩⟩

def traits (n : Native) : Code Unit :=
  .read fun h =>
    require (SpeciesScripts.callable h (.object n.id) = true)
      (require ((SpeciesScripts.kind h n.id).constructible = false) (.done ()))

theorem traits_iff {n : Native} : Runs machine (traits n) h () t ↔
    SpeciesScripts.callable h (.object n.id) = true ∧
      ¬ SpeciesEdits.HasConstruct h n.id ∧ h = t := by
  rw [traits,Runs.read_iff,require_iff,require_iff,Runs.done_iff,← SpeciesEdits.slot_iff]
  cases (SpeciesScripts.kind h n.id).constructible with
  | false => exact ⟨fun ⟨call,_,_,eq⟩ => ⟨call,Bool.false_ne_true,eq⟩,
      fun ⟨call,_,eq⟩ => ⟨call,rfl,rfl,eq⟩⟩
  | true => exact ⟨fun no => (by cases no.2.1),fun bad => False.elim (bad.2.1 rfl)⟩

theorem independent (p : SpeciesProbes.Program) (answer : Bool) (fault : SpeciesScripts.Fault) :
    install {p with answer := answer, fault := fault} = install p := rfl

end JsProof.JSCert.Registered.ArrayProbeVM
