import FlowClassEditStore

/-! Unsupported setters block the trace. A getter-only or read-only
    property instead produces a JS TypeError and keeps the current heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EditScripts.EditFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open SearchEffects

def writeAt (i : ObjectId) (k : Key) (v : V) : ResultCode Unit :=
  .read fun h =>
  (Flow.OrdinaryAccess.lookup i k h.nodes.length).bind fun
  | some ⟨_,.accessor _ (some _) ..⟩ => .blocked "setter outside array edit profile"
  | some ⟨_,.accessor _ none ..⟩ | some ⟨_,.data _ false ..⟩ => .done .typeError
  | _ => if ArrayScripts.isArray (project h) i then array i k v else ordinaryStore i k v

theorem write_effect (i k v h) : effect (writeAt i k v) h = put h i k v := by
  rw [writeAt,effect,put]
  have seen : Reads h (Flow.OrdinaryAccess.lookup i k h.nodes.length)
      (search h i k h.nodes.length) :=
    Flow.Linear.effect_of_implements (Flow.OrdinaryAccess.lookup_iff ..) h
  apply seen.then_do
  have writable : effect
      (if ArrayScripts.isArray (project h) i then array i k v else ordinaryStore i k v) h =
      if ArrayScripts.isArray (project h) i then arrayPut h i k v else ordinaryPut h i k v := by
    cases ArrayScripts.isArray (project h) i
    · exact ordinary_effect ..
    · exact array_effect ..
  intro d
  cases d with
  | none => exact writable
  | some hit =>
    obtain ⟨_,prop⟩ := hit
    cases prop with
    | data _ w => cases w; rfl; exact writable
    | accessor _ s => cases s <;> rfl

theorem unmodeledSetter {h : Realm} {i k owner getter id en conf}
    (seen : search h i k h.nodes.length =
      some (some ⟨owner,.accessor getter (some id) en conf⟩))
    (v result t) : ¬ Runs machine (writeAt i k v) h result t := by
  rw [Flow.Linear.runs_iff,write_effect,put,seen]
  intro bad
  cases bad

theorem readonly {h : Realm} {i k owner value en conf}
    (seen : search h i k h.nodes.length =
      some (some ⟨owner,.data value false en conf⟩)) (v) :
    Runs machine (writeAt i k v) h .typeError h := by
  rw [Flow.Linear.runs_iff,write_effect,put,seen]
  rfl

def deleteAt (i : ObjectId) (k : Key) : ResultCode Unit :=
  .read fun h =>
  fetch (h.node i) fun o =>
    match o.own k with
    | none => .done (.normal ())
    | some d =>
      if d.configurable then .write (h.setNode i (o.erase k)) (.done (.normal ()))
      else .done .typeError

theorem delete_effect (i k h) : effect (deleteAt i k) h = erase h i k := by
  rw [deleteAt,effect,erase]
  cases h.node i with
  | none => rfl
  | some o =>
    rw [Option.map_some,deleteFrom]
    dsimp only [fetch]
    cases o.own k with
    | none => rfl
    | some d =>
      dsimp only
      cases d.configurable <;> rfl

end JsProof.Test262.EditScripts.EditFlow
