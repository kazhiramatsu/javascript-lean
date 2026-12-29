import Test262StackProbeEnumeration
import ObjectJSONWriteMachine

/-!
The default JSON.stringify wrapper is allocated, then toJSON lookup misses, filtering yields no enumerable own names and the shared JSON writer emits an empty object. None of the number, unknown receiver or call policies are used.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackProbe
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

def json : JSONWrite.Ops (List ObjectId) where
  getV h v k := match v with
    | .object i => Objects.get unused h i (.string k) v 4
    | _ => none
  callable _ := false
  call _ _ _ _ := none
  unbox h i := some (.normal (.value (.object i)),h)
  isArray h _ := some (.normal false,h)
  length _ _ := none
  keys h i := (h.node i).map (fun o => (.normal (keys o),h))
  number _ := none

def wrap (u : Store) (i : ObjectId) := (place u false (Reviver.root 0 (.object i))).2

theorem noHook (ok : Frame h) (seen : h.node i = some (object f s)) :
    Get unused h i (.string JSONWrite.field) (.object i) 4 (.normal .undef,h) := by
  have root := ok.root
  have basic := ok.original.home
  have native := ok.proto f
  refine ⟨none,.parent seen rfl (j := address f) rfl ?_,.absent⟩
  cases f
  · exact .parent basic rfl (j := 0) rfl (.missing root rfl rfl)
  all_goals
    exact .parent native rfl (j := home) rfl (.parent basic rfl (j := 0) rfl
      (.missing root rfl rfl))

theorem formatted (ok : Frame u) (seen : u.node i = some (object f s)) :
    JSONWrite.Starts json 1 {} 0 u (.object i) (.normal (some (ascii "{}")),wrap u i) := by
  let t := wrap u i
  let j := u.nodes.length
  have root : t.node j = some (Reviver.root 0 (.object i)) :=
    ErrorIdentity.place_node u false (Reviver.root 0 (.object i))
  have item : t.node i = some (object f s) := ErrorIdentity.place_preserves false _ seen
  have first : Get unused t j (.string []) (.object j) 4 (.normal (.object i),t) :=
    ⟨_,.own root rfl,.data⟩
  have stays : Get unused t i (.string JSONWrite.field) (.object i) 4 (.normal .undef,t) := noHook (ok.placed _ _) item
  have prep : JSONWrite.prepare json .all t j [] = some (.normal (.value (.object i)),t) := by
    unfold JSONWrite.prepare
    change Reviver.thenDo (Objects.get unused t j (.string []) (.object j) 4) _ = _
    rw [get_iff.mp first]
    change Reviver.thenDo (Reviver.thenDo
      (Objects.get unused t i (.string JSONWrite.field) (.object i) 4) _) _ = _
    rw [get_iff.mp stays]
    rfl
  have names : JSONWrite.fields json .all i false t = some (.normal [],t) := by
    change (t.node i).map (fun o => (Objects.Completion.normal (keys o),t)) = _
    rw [item];rfl
  apply JSONWrite.start_iff.mp
  change JSONWrite.run json 1 {settings := {}} t j [] = _
  rw [JSONWrite.run,prep]
  change Reviver.thenDo (JSONWrite.fields json .all i false t) _ = _
  rw [names]
  rfl

end JsProof.Test262.StackProbe
