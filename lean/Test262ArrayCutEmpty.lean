import Test262ArrayCutSplice

/-!
Decompose LengthOfArrayLike, allocation and final Set for splice().
Nothing is copied, but the getter and setter are both observable.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCut
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArrayCopy (boolProto)
open ArrayAt.Read (series)
open IteratorCells.Id (numberProto stringProto)

open ArrayEdge.Read (throwing)
open IteratorMutate (increment increased)

open ArraySearch (Offset toLength)

variable {c : Trace} {v : V} {g h t u : Memory} {index : Nat} {n : Offset}

theorem obtained (ok : (ops c.calls).base.get c.start source lengthKey = some (.normal v,g)) :
    v = .primitive c.size ∧ Increased c.start g getsKey := by
  change Objects.get c.calls c.start source lengthKey (.object source) c.start.nodes.length =
    some (.normal v,g) at ok
  have hit : search c.start source lengthKey c.start.nodes.length =
      some (some ⟨source,.accessor (some getterId) (some setterId) true true⟩) := rfl
  rw [Objects.get,hit] at ok
  exact getter (Option.some.inj ok)

abbrev live (t : Memory) :=
  search t source lengthKey t.nodes.length =
    some (some ⟨source,.accessor (some getterId) (some setterId) true true⟩)

theorem saved (ready : live t)
    (ok : (ops c.calls).put t source lengthKey v = some (.normal (),u)) :
    Stored t u v := by
  obtain ⟨r,assignment,result⟩ := writes ok
  have wrote := set_iff.mp assignment
  rw [Objects.set,ready] at wrote
  change some (Outcome.map (fun _ => true) (c.calls setterId (.object source) [v] t)) = _ at wrote
  cases invoked : c.calls setterId (.object source) [v] t with
  | mk status final =>
    rw [invoked] at wrote
    cases wrote
    cases status with
    | normal => cases result;exact (setter invoked).2
    | _ => cases result

theorem no_args (measureDone : ArrayEdit.measure (ops c.calls) c.start source = some (.normal n,h))
    (allocated : (ops c.calls).allocate h source 0 = some (.normal index,t)) :
    ArrayEdit.prepare (ops c.calls) c.start (splice []) =
      some (.normal (script index (toLength n) []),t) := by
  let o := ops c.calls
  let r := splice []
  have initialRead : o.base.convert h r.start = some (.normal (.natural 0),h) := rfl
  have last : ArrayEdit.remaining o h r = some (.normal (.natural 0),h) := rfl
  rw [ArrayEdit.captured (r:=r) (i:=source) (t:=c.start) rfl measureDone initialRead last]
  have shape : r.plan source index (toLength n) (.natural 0) (.natural 0) =
      script index (toLength n) [] := by
    change ArrayEdit.Plan.mk .splice source index (toLength n) (min (toLength n) 0) 0 [] = _
    rw [Nat.min_eq_right (Nat.zero_le _)]
    rfl
  rw [← shape]
  apply ArrayEdit.allocated
  · exact ArraySearch.length_bounded n
  · exact allocated

theorem getter_size (step : (ops c.calls).base.get c.start source lengthKey = some (.normal v,g))
    (converted : (ops c.calls).base.convert g v = some (.normal n,h)) :
    ArrayEdit.measure (ops c.calls) c.start source = some (.normal n,h) :=
  (ArrayEdit.measured step).trans converted
end JsProof.Test262.ArrayCut
