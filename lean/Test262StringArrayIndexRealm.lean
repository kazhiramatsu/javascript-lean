import Test262ArraySearchLaws
import Test262GeneratorMetaRealm
import Test262StringPatternSyntax

/-! Use Array's nonnumeric element form and emit the fresh indexed
own properties. The method names are ordinary inherited properties
of that same array. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.StringArrayIndex
open Objects
open Values (Datum Text)
open PrimitiveHome (key)
open ArrayScripts (arrayProto arrayCtor functionProto lookup declare allocate isArray noCalls)
open SearchScripts (Realm V ops)
open ArraySearch (Method Request Searches answer)

def forward := SearchScripts.initial.nodes.length
def backward := forward + 1
def realm : Realm :=
  let h := SearchScripts.initial
  let o := (h.node arrayProto).getD {}
  let v := (h.node arrayCtor).getD {}
  let t := h.setNode arrayProto
    ((o.put (key "indexOf") (BoxedBrand.link forward)).put
      (key "lastIndexOf") (BoxedBrand.link backward))
  let u := t.setNode arrayCtor
    (v.put (key "prototype") (.data (.object arrayProto) false false false))
  {u with nodes := u.nodes ++ [GeneratorMeta.fn functionProto "indexOf" 1,
    GeneratorMeta.fn functionProto "lastIndexOf" 1]}

theorem constructor_prototype :
    Get noCalls realm arrayCtor (key "prototype") (.object arrayCtor) 1
      (.normal (.object arrayProto),realm) := get_iff.mpr rfl

def text (s : Text) : V := .primitive (.text s)

theorem elements (xs : List Text) : ¬ Arrays.numeric (xs.map text) := by
  rintro ⟨x,eq⟩
  cases xs <;> cases eq

def create (id : String) (xs : List Text) : Option Realm := do
  let o ← Arrays.construct (some arrayProto) (xs.map text)
  let (v,t) := allocate realm o
  return declare t id v

def Created (id : String) (xs : List Text) (h : Realm) :=
  Get noCalls realm arrayCtor (key "prototype") (.object arrayCtor) 1
    (.normal (.object arrayProto),realm) ∧ ∃ o t i,
    Arrays.Constructs (some arrayProto) (xs.map text) (some o) ∧
    allocate realm o = (.object i,t) ∧ realm.node i = none ∧ h.node i = some o ∧
    isArray h i = true ∧ h = declare t id (.object i) ∧ o.prototype = some arrayProto ∧
    Arrays.lengthOf o = some (xs.length,true) ∧
    ∀ k, k < Arrays.maxLength →
      o.own (Assign.indexKey k) = (Arrays.slot ((xs.map text).map some) k).map Descriptor.fresh

theorem created {id : String} (ok : create id xs = some h) : Created id xs h := by
  unfold create at ok
  obtain ⟨o,build,done⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨i,eq,fresh,allocated,tag,_⟩ := ArrayScripts.allocate_fresh realm o
  obtain ⟨base,hsize⟩ := Arrays.construct_length build
  have len : Arrays.lengthOf o = some (xs.length,true) := by
    rcases hsize with n | ⟨x,_,same,_⟩
    · rw [List.length_map] at n; exact n.2
    · exact False.elim (elements xs ⟨x,same⟩)
  cases done
  refine ⟨constructor_prototype,o,(allocate realm o).2,i,Arrays.construct_iff.mp build,
    ?_,fresh,allocated,tag,?_,base,len,Arrays.construct_slot build (elements xs)⟩
  · exact Prod.ext eq rfl
  · exact congrArg (declare (allocate realm o).2 id) eq

end JsProof.Test262.StringArrayIndex
