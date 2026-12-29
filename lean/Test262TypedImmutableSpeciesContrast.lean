import Test262TypedImmutableSpeciesRun

/-!
The destination in the accepted scripts meets both the numeric minimum
and element-content requirements. The same slot and length tests pass
if only read access is requested. This separates the proposal's new
write restriction from other causes of TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

open TypedArrays.Immutable (World Transferred)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot Filled)
open TypedImmutableGate (Converted Prepared column length full)
open DataViews (Bytes zeros)

open TypedArrays.Immutable.Create (Produced)
open TypedArrays.Species (Arguments)
open SpeciesConstructor (ctorKey)

theorem enough (op : Method) : requesting op ≤ 2 := by cases op <;> decide

theorem readPass {e : Element} {a : Snapshot} {le : Bool} {ys : Column} {w : World}
    (kind : a.record.view.element = e) (size : ys.length = 2) (out : Prepared e le ys w)
    (op : Method) (s : State) :
    Produced (ops w e ys.length) (fun _ => w.locked) .read (receiver a) (.size (requesting op))
      (point s) (.normal (full e ys.length 1),point (finished (lookup s) (requesting op))) := by
  have ok : TypedArrays.Species.Sufficient (receiver a).view.element (.size (requesting op))
      (full e ys.length 1) := by
    refine ⟨⟨_,length ..,Nat.le_trans (enough op) (Nat.le_of_eq size.symm)⟩,?_⟩
    exact congrArg TypedArrays.Species.big kind.symm
  refine .normal (a:=6) (t:=point (lookup s)) (selected s)
    (.normal (a:=.object 3) (t:=point (finished (lookup s) (requesting op))) rfl (Prod.ext ?_ rfl))
  rw [TypedArrays.Immutable.Create.read_only]
  exact TypedArrays.Species.validated.mpr ⟨out.valid,ok⟩
end JsProof.Test262.TypedImmutableSpecies
