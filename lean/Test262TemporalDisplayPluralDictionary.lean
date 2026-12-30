import Test262TemporalDisplayPluralFormat
import ObjectIdentityCompare

/-!
The plural comes from the helper's ten-property object. The callback must finish normally for each spelling. Equal error responses do not count as a successful comparison.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayPlural
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live Ready)
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Bag Pristine)
open TemporalStringPrecision (Query Saved Observed Bound bound site settings)
open Objects.Temporal.Options (Field Measure)
open Objects.Temporal.StringPrecision (Setting printValue displayDuration Printed)
open Resolution (singular plural names)
open GeneratorMeta (key V ascii)
variable {v : Payload} {s x y : Text} {xs : List Text} {f : Family} {u : Measure}
variable {cfg : Setting}
variable {S : Type} {r : Realm} {fn i j k m n off a : ObjectId} {w t z h : World S}
variable {strict : Bool}

def dictionary (proto : ObjectId) :=
  Options.measures.foldr
    (fun u o => o.put (key u.name) (.fresh (str (plural u))))
    ({prototype := some proto} : Object)

def Holds (r : Realm) (w : World S) (m : ObjectId) :=
  w.heap.node m = some (dictionary r.objectProto)

theorem Holds.keep (h : Holds r w m) (ext : w.extendsHeap t) : Holds r t m :=
  (ext.2 _ _ h).1

theorem Holds.read (h : Holds r w m) (u : Measure) :
    IntrinsicOwn.Reads w.heap m (.string (singular u)) (str (plural u)) := by
  apply IntrinsicOwn.HasSlot.read (w := true) (e := true) (c := true)
  refine ⟨_,h,?_⟩
  cases u <;> rfl

def valid (v : Payload) (x : Text) : Bool :=
  match Options.unitName x with
  | none => false
  | some u => decide (x = singular u) && (compute v x).isSome

theorem compared (ok : valid v x = true) :
    ∃ u s, x = singular u ∧ compute v x = some s ∧ compute v (plural u) = some s ∧
      Query.test v (query "singularValue" x s) = true ∧
      Query.test v (query "pluralValue" (plural u) s) = true := by
  rw [valid] at ok
  split at ok
  · cases ok
  · rename_i u _
    rw [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,ok⟩ := ok
    cases hit : compute v (singular u) with
    | none => rw [hit] at ok; cases ok
    | some s =>
      have other := (equivalent v u).trans hit
      exact ⟨u,s,rfl,rfl,other,answer _ hit,answer _ other⟩

end JsProof.Test262.TemporalDisplayPlural
