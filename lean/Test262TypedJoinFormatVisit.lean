import Test262TypedJoinFormatMap

/-!
Each event has the original array receiver, the original element and
its actual index. The typed Get precedes depositing the result in the
map output. A wrong index or output target leaves this profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take number Reader)
open TypedJoin (Separator argument convert initial)
open TypedCallback.Read (binding)
open Assignments (ascii)
open TypedWindow (Memory Event)
open ArrayJoin (item)
open TypedArrayIndex (Snapshot)
open TypedJoin (strings codec)

namespace Mapping
open ArrayJoin.Dense (array indexed property)
open ArrayCallback (Loop Trail Tick Progress Invocation indexValue Visits)

variable {xs : Column} {a : Snapshot} {r : Format} {k : Nat} {x : Datum}
  {n : Number} {acc : List Text}

theorem called (r : Format) (x : Datum) (hit : (TypedJoin.base a).get (live k acc)
    a.record.id (Assign.indexKey k) = some (.normal (.primitive (.number n)),live k acc)) :
    call a r (live k acc) (args k (rawValue x)) =
      some (.normal (asText (r.format n)),live k acc) := by
  unfold args live call
  dsimp only
  unfold _root_.guard
  rw [ite_eq_left rfl]
  dsimp only [Bind.bind,Option.bind,Pure.pure]
  unfold live at hit
  rw [hit]

theorem saved (s : Text) (k : Nat) (acc : List Text) :
    put (live k acc) arrayId k (asText s) = some (.normal (),live (k+1) (s::acc)) := by
  unfold asText live put
  dsimp only
  unfold _root_.guard
  rw [ite_eq_left ⟨rfl,rfl⟩];rfl

theorem tick (small : xs.length ≤ 10) (r : Format)
    (got : item xs k = some x)
    (hit : (TypedJoin.base a).get (live k acc) a.record.id (Assign.indexKey k) =
      some (.normal (.primitive (.number n)),live k acc)) :
    (loop xs a r).tick (live k acc) {} k =
      some ⟨event k x,.normal (.more {}),live (k+1) (r.format n::acc)⟩ := by
  have offset : (loop xs a r).window.index k = k := Nat.zero_add _
  rw [Loop.tick]
  dsimp only
  rw [offset,present small a r _ got]
  change ((loop xs a r).present (live k acc) {} k (rawValue x)).map _ = _
  rw [Loop.present,ArrayCallback.ordinary_call (plain:=rfl)]
  dsimp only
  change ((call a r (live k acc) (args k (rawValue x))).bind _).map _ = _
  rw [called r x hit]
  change ((put (live k acc) arrayId k (asText (r.format n))).map _).map _ = _
  rw [saved]
  rfl

end Mapping
end JsProof.Test262.TypedJoinFormat
