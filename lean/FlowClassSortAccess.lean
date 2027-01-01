import FlowClassSortClosure

/-! Getter and setter selection is made against the current prototype
    chain. The receiver stays fixed even for an inherited accessor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SortScripts.SortFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)
open SearchEffects.HookFlow (term term_effect)
open EditScripts.EditFlow (writeAt write_effect)

def load (env : Context) (i : ObjectId) (k : Key) : ResultCode V :=
  .read fun h => (Flow.OrdinaryAccess.lookup i k h.nodes.length).bind fun hit =>
    match hit.map Found.descriptor with
    | none | some (.accessor none ..) => .done (.normal .undef)
    | some (.data v ..) => .done (.normal v)
    | some (.accessor (some id) ..) => getter env i id

def store (env : Context) (i : ObjectId) (k : Key) (v : V) : ResultCode Unit :=
  .read fun h => (Flow.OrdinaryAccess.lookup i k h.nodes.length).bind fun
  | some ⟨_,.accessor _ (some id) ..⟩ => setter env i id v
  | _ => writeAt i k v

theorem located (i k) (h : Realm) : Reads h (Flow.OrdinaryAccess.lookup (S := State) i k h.nodes.length)
    (search h i k h.nodes.length) :=
  Flow.Linear.effect_of_implements (Flow.OrdinaryAccess.lookup_iff ..) h

theorem load_effect (env i k h) : effect (load env i k) h = SortScripts.get env h i k := by
  rw [load,effect,SortScripts.get]
  apply (located i k h).then_do
  intro hit
  cases hit.map Found.descriptor with
  | none => rfl
  | some d =>
    cases d with
    | data => rfl
    | accessor get =>
      cases get with
      | none => rfl
      | some id => exact getter_effect env i id h

theorem store_effect (env i k v h) : effect (store env i k v) h = SortScripts.put env h i k v := by
  rw [store,effect,SortScripts.put]
  apply (located i k h).then_do
  intro hit
  cases hit with
  | none => exact write_effect i k v h
  | some found =>
    obtain ⟨owner,d⟩ := found
    cases d with
    | data => exact write_effect i k v h
    | accessor g s =>
      cases s with
      | none => exact write_effect i k v h
      | some id => exact setter_effect env i id v h

theorem inherited_setter {env i k v} {h : Realm} {owner g id en conf out t}
    (hit : search h i k h.nodes.length = some (some ⟨owner,.accessor g (some id) en conf⟩)) :
    Runs machine (store env i k v) h out t ↔ Runs machine (setter env i id v) h out t := by
  rw [Flow.Linear.runs_iff,Flow.Linear.runs_iff,store_effect,setter_effect,SortScripts.put,hit]
  rfl

end JsProof.Test262.SortScripts.SortFlow
