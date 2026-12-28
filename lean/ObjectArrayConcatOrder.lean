import ObjectArrayConcat
import ObjectArraySpecies

/-!
ECMA-262 (2025) §§10.4.2.3, 23.1.3.2 and 23.1.3.2.1.
A zero-width spread still has observable property reads. Compose
species construction, both spread checks, one own definition and the
final length assignment without erasing the intermediate heaps.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayConcat.Order
open Values

variable {S : Type} {ops : Ops S} {species : ArraySpecies.Ops S}
  {h u t v w z : Heap S} {id k : ObjectId} {ctor arg : Value} {out : Outcome S Value}

theorem begin_after_ctor
    (link : ∀ h i, ops.range.edit.allocate h i 0 = ArraySpecies.create species h i 0)
    (yes : species.isArray h id = some (.normal true,h))
    (seen : species.get h id ArraySpecies.ctorKey = some (.normal ctor,u))
    (allocated : ArraySpecies.via species u 0 ctor = some (.normal k,t)) :
    beginCall ops h (.object id) = some (.normal (id,k),t) := by
  refine begin_iff.mpr ⟨h,rfl,?_⟩
  rw [link,ArraySpecies.selected yes seen]
  exact allocated

theorem empty {after : Heap S}
    (seen : ops.range.edit.base.get h id (.symbol ops.spreadSymbol) = some (.normal .undef,u))
    (array : ops.isArray u id = some (.normal true,after))
    (len : ArrayEdit.measure ops.range.edit after id = some (.normal (.natural 0),t)) :
    segment ops h (.object id) = some (.normal (.spread id 0),t) :=
  measured ((default_brand (ops:=ops) seen).trans array) len

theorem whole
    (seen : ops.range.edit.base.get h id (.symbol ops.spreadSymbol) = some (.normal .undef,u))
    (plain : ops.isArray u id = some (.normal false,t)) :
    segment ops h (.object id) = some (.normal (.item (.object id)),t) :=
  unspread ((default_brand (ops:=ops) seen).trans plain)

theorem one
    (start : beginCall ops h (.object id) = some (.normal (id,k),t))
    (first : segment ops t (.object id) = some (.normal (.spread id 0),u))
    (second : segment ops u arg = some (.normal (.item arg),v))
    (written : ops.range.edit.create v k 0 arg = some (.normal (),w))
    (finished : finish ops k w 1 = some out) :
    Executes ops h (.object id) [arg] out 1 := by
  have source : select ops t 0 (.object id) = some (.normal (.spread id 0),u) := by
    rw [select,first];rfl
  have item : select ops u 0 arg = some (.normal (.item arg),v) := by
    rw [select,second];rfl
  exact .run start (.more source .done (.more item (.more written .done) (.done finished)))

end JsProof.Objects.ArrayConcat.Order
