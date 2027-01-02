import FlowClassStringCodesFile
import FlowClassStringRawFile
import Test262StringCodeAlias

/-! An alias is a saved reference to the original function object. Removing the descriptor changes its owner and leaves the saved binding and the object itself intact. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCodeAlias.AliasFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V get get_effect)
open StringCodes (Method)
open StringCodes.CodesFlow (resolve resolve_iff reference reference_iff inputs_iff applyMethod apply_iff)
open StringCalls.ArgumentFlow (input)
open PrimitiveHome (key)
open Values (Text)

open StringRaw.RawFlow (store store_iff)

def erase (i : ObjectId) (k : Key) : Code Unit :=
  (Flow.ObjectEffect.lift (fun h => Deletion.remove h i k)).bind fun out =>
    expectTrue (decide (out = .normal true))

theorem erase_iff {i k h t} :
    Runs machine (erase i k) h () t ↔ Deletion.Removed h i k (.normal true,t) := by
  rw [erase,Runs.bind_iff,← Deletion.remove_iff]
  constructor
  · rintro ⟨out,u,changed,check⟩
    obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp check
    cases of_decide_eq_true eq
    exact (Flow.ObjectEffect.atomic _).mp changed
  intro changed
  exact ⟨_,_,(Flow.ObjectEffect.atomic _).mpr changed,
    (Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def capture (m : Method) (name : String) : Code Unit :=
  (resolve m).bind fun _ => (store name (.object m.id)).bind fun _ =>
  (reference 34 (key "String") 35).bind fun _ => (erase 35 (key m.name)).bind fun _ =>
  .read fun h => expectTrue (decide (h.extra.read name = some (.object m.id)))

theorem capture_runs (m name) :
    Runs machine (capture m name) initial () (after m name) := by
  obtain ⟨picked,global,removed,_,bound,_⟩ := saved_value m name
  exact Runs.bind_iff.mpr ⟨_,_,resolve_iff.mpr picked.1,
    Runs.bind_iff.mpr ⟨_,saved m name,store_iff.mpr rfl,
      Runs.bind_iff.mpr ⟨_,_,reference_iff.mpr global,
        Runs.bind_iff.mpr ⟨_,_,erase_iff.mpr removed,
          Runs.read_iff.mpr ((Confirms.test ..).run.mpr ⟨decide_eq_true bound,rfl⟩)⟩⟩⟩⟩

theorem capture_iff {m name h} :
    Runs machine (capture m name) initial () h ↔ Saved m name ∧ h = after m name := by
  have actual := capture_runs m name
  constructor
  · intro run
    have eq := Option.some.inj ((Flow.Linear.runs_iff.mp run).symm.trans
      (Flow.Linear.runs_iff.mp actual))
    exact ⟨saved_value m name,congrArg Prod.snd eq⟩
  exact fun ⟨_,eq⟩ => eq.symm ▸ actual

end JsProof.Test262.StringCodeAlias.AliasFlow
