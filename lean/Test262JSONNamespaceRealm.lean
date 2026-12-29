import Test262MethodExtensions
import Test262PrototypeGlobalsRealm
import Test262IntrinsicTypeSites
import ObjectForInSilent
import Test262NumberRangeTerms

/-! The ordinary JSON object has no [[Call]] or [[Construct]]. Its
methods come from the annual tables, separate from any assertion.
Adding non-enumerable methods or symbols cannot add a for-in visit. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONNamespace
open Objects
open PrototypeGlobals (key reference install objectPrototype globalObject)

def methods : Properties.Table :=
  (Properties.standard "JSON" ++ MethodExtensions.edition26).filter (·.owner == ["JSON"])

theorem standard : methods.map (·.key) = ["parse","stringify","isRawJSON","rawJSON"] := by rfl

def Hidden (o : Object) : Prop :=
  ∀ k d, o.own (.string k) = some d → d.enumerable = false

theorem put_hidden {o d} (hidden : Hidden o) {name : Key}
    (invisible : Descriptor.enumerable d = false) : Hidden (o.put name d) := by
  intro k v found
  match decEq (.string k) name with
  | isTrue same =>
    rw [same,Object.own_put] at found
    cases found
    exact invisible
  | isFalse other =>
    rw [Object.own_put_other o other d] at found
    exact hidden k v found

theorem methods_hidden (table : Properties.Table) (id : ObjectId) (o : Object)
    (quiet : Hidden o) : Hidden (install table id o) := by
  induction table generalizing id o with
  | nil => exact quiet
  | cons m ms ih => exact ih _ _ (put_hidden quiet rfl)

theorem prototype_hidden : Hidden objectPrototype := by
  apply methods_hidden
  change Hidden (({} : Object).put (key "constructor") (reference PrototypeGlobals.object))
  apply put_hidden _ rfl
  intro k d hit
  cases hit

def id := PrototypeGlobals.nodes.length

def tag : Object :=
  { prototype := some PrototypeGlobals.root,
    properties := [(.symbol 0,.data (GeneratorMeta.str "JSON") false false true)] }

def jsonObject := install methods (id+1) tag

theorem json_hidden : Hidden jsonObject := by
  apply methods_hidden
  intro k d hit
  cases hit

def initial : Heap Nat :=
  let world : Heap Nat :=
    ⟨PrototypeGlobals.nodes ++ [jsonObject] ++ methods.map PrototypeGlobals.builtin,0⟩
  world.setNode PrototypeGlobals.global (globalObject.put (key "JSON") (reference id))

def Resolves :=
  Search initial PrototypeGlobals.global (key "JSON") 1
    (some ⟨PrototypeGlobals.global,reference id⟩)

theorem resolved : Resolves := by
  apply search_iff.mpr
  rfl

theorem quiet : ForIn.Silent initial (some id) :=
  .link (o := jsonObject) rfl json_hidden
    (.link (o := objectPrototype) rfl prototype_hidden .stop)

theorem visits (body : ForIn.Body Nat) {xs t} :
    ForIn.Walk body initial (ForIn.start id) xs t ↔ xs = [] ∧ t = initial := by
  refine ⟨quiet.only,?_⟩
  rintro ⟨rfl,rfl⟩
  exact quiet.no_visits body

end JsProof.Test262.JSONNamespace
