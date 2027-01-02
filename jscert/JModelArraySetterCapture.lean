import JModelArraySetterStore

/-! The access path chooses between setter dispatch and ordinary writes,
including array length changes. Successful accessor assignment proves
that the captured binding already existed and records one call. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArraySetterVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence insist runs_iff effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Test262.SetterScripts (V Realm Registry Machine State)
open Test262.SearchEffects.HookFlow (Code ResultCode)
variable {entries : Registry} {h t u : Realm} {i : ObjectId} {k : Key} {v : V}

open Test262.SetterScripts (external resolve commit)
open Test262.SearchEffects.HookFlow (update update_effect)

def store (entries : Registry) (i : ObjectId) (k : Key) (v : V) : Code Unit :=
  .read fun h => (Flow.OrdinaryAccess.lookup i k h.nodes.length).bind fun hit =>
    match hit with
    | some ⟨_,.accessor _ (some _) ..⟩ => attempt entries i k v
    | _ => update i k v

theorem store_effect (entries i k v h) : effect (store entries i k v) h =
    (SetterScripts.store entries h i k v).map receipt := by
  rw [store,effect,SetterScripts.store]
  have located : Reads h (Flow.OrdinaryAccess.lookup i k h.nodes.length)
      (search h i k h.nodes.length) :=
    effect_of_implements (Flow.OrdinaryAccess.lookup_iff ..) h
  apply Flow.Linear.Gate.after located
  intro hit
  rcases hit with _|⟨owner,(_|⟨_,(_|_),_,_⟩)⟩
  · exact update_effect ..
  · exact update_effect ..
  · exact update_effect ..
  · exact attempted ..

theorem stored : Runs machine (store entries i k v) h () t ↔
    SetterScripts.store entries h i k v = some t := by
  rw [runs_iff,store_effect]
  cases SetterScripts.store entries h i k v <;> constructor <;> intro eq <;> cases eq <;> rfl

theorem captured {owner setter getter en conf}
    (found : search h i k h.nodes.length = some (some ⟨owner,.accessor getter (some setter) en conf⟩)) :
    Runs machine (store entries i k v) h () t ↔
    ∃ name, resolve setter entries = some name ∧ (SearchEffects.lookup h name).isSome = true ∧
      Objects.Set (external entries) h i k v (.object i) h.nodes.length (.normal true,t) ∧
      t = commit h setter (.object i) v name ∧
      SearchEffects.lookup t name = some v ∧
      t.extra.calls = (setter,.object i) :: h.extra.calls ∧ t.nodes = h.nodes := by
  rw [stored]
  constructor
  · intro run
    obtain ⟨name,entry,bound,set,rfl⟩ := SetterScripts.stored found run
    exact ⟨_,entry,bound,set,rfl,SetterScripts.committed ..⟩
  · rintro ⟨_,entry,bound,_,rfl,_⟩
    exact (SetterScripts.registered found entry bound v).2

end JsProof.JSCert.Registered.ArraySetterVM
