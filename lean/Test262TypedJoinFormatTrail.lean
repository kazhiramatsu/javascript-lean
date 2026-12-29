import Test262TypedJoinFormatVisit

/-!
The trace visits every present raw cell in order. Its final writes
read back as the list that is subsequently joined.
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

def events : Nat → Column → List ArrayCallback.Event
  | _,[] => []
  | i,x::xs => event i x :: events (i+1) xs

def complete (n : Nat) (seen : List Text) (es : List ArrayCallback.Event) : Trail State :=
  ⟨.normal (.object arrayId),live n seen,es⟩

variable {xs tail : Column} {ns : List Number} {a : Snapshot} {k : Nat}

theorem travel (small : xs.length ≤ 10) (r : Format)
    (reads : TypedJoin.ReadFrom a k (ns.map Datum.number))
    (endAt : xs.length = k + ns.length) (count : tail.length = ns.length)
    (seen : ∀ j x, item tail j = some x → item xs (k+j) = some x) (acc : List Text) :
    Visits (loop xs a r) (live k acc) {} k
      (complete xs.length ((words r ns).reverse ++ acc) (events k tail)) := by
  induction ns generalizing k tail acc with
  | nil =>
    cases tail with
    | cons => cases count
    | nil =>
      have same : xs.length = k := endAt
      rw [same]
      exact .done (Nat.not_lt.mpr (Nat.le_of_eq same))
  | cons n ns ih =>
    cases tail with
    | nil => cases count
    | cons x tail =>
      have remaining : xs.length = k+1+ns.length := by
        rw [endAt,Nat.add_assoc,Nat.add_comm 1];rfl
      have present : k < (loop xs a r).length := by
        change k < xs.length
        rw [remaining];exact Nat.le_add_right _ _
      have next : ∀ j x, item tail j = some x → item xs (k+1+j) = some x := by
        intro j value found
        rw [Nat.add_assoc,Nat.add_comm 1]
        exact seen (j+1) value found
      have step := tick (k:=k) small r (seen 0 x rfl)
        (reads 0 (.number n) rfl State (live k acc))
      have rest := ih reads.tail remaining (Nat.succ.inj count) next (r.format n::acc)
      have write : (words r (n::ns)).reverse ++ acc =
          (words r ns).reverse ++ (r.format n :: acc) := by
        rw [words,List.map_cons,List.reverse_cons,List.append_assoc]
        rfl
      rw [write]
      exact Visits.more present step rfl rest

theorem mapped (small : xs.length ≤ 10) (r : Format)
    (reads : TypedJoin.ReadFrom a 0 (ns.map Datum.number)) (count : xs.length = ns.length) :
    ArrayCallback.Executes (ops xs a r) (live 0 []) request
      (complete xs.length (words r ns).reverse (events 0 xs)) := by
  have path := travel small r reads (count.trans (Nat.zero_add _).symm)
    count (fun i _ hit => by rw [Nat.zero_add];exact hit) []
  rw [List.append_nil] at path
  exact .ready (prepared small a r) path

theorem recovered (r : Format) (ns : List Number) :
    (live xs.length (words r ns).reverse).extra.2.reverse = words r ns :=
  List.reverse_reverse _

end Mapping
end JsProof.Test262.TypedJoinFormat
