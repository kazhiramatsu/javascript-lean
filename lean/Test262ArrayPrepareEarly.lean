import Test262ArrayPrepareCall
import Test262ArrayPrepareUnresolved

/-!
An array-like object can have a length greater than 2^32−1.
Show that the method throws RangeError before the first index even
when that index is present. A failed ToPrimitive instead preserves
the final conversion heap and raises TypeError.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrepare
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
variable {p : Call} {t : Memory} {n : Nat}

theorem numeric_capture (len : p.receiver.size = .direct n)
    (safe : n ≤ ArraySearch.limit) :
    ArrayCallback.prepare (ops p) p.initial p.request =
      ArrayCallback.ready (ops p) p.request source n p.initial := by
  have conv : (ops p).base.convert p.initial p.receiver.size.raw =
      some (.normal (ArraySearch.truncate (.ofNat n)),p.initial) := by rw [len]; rfl
  have ready := ArrayCallback.captured (ops:=ops p) (h:=p.initial) (r:=p.request)
    (i:=source) (t:=p.initial) rfl (get_iff.mp (own_length p)) conv
  rw [ArraySearch.length_nat safe] at ready
  exact ready

theorem before_indices (len : p.receiver.size = .direct n)
    (safe : n ≤ ArraySearch.limit) (tooBig : Arrays.maxLength < n)
    (map : p.method = .map) :
    ArrayCallback.Executes (ops p) p.initial p.request
      ⟨.throwValue (exception rangeProto p.initial).1,(exception rangeProto p.initial).2,[]⟩ := by
  apply ArrayCallback.Executes.thrown
  rw [numeric_capture len safe,ArrayCallback.ready]
  have callable : (ops p).callable p.initial p.request.callback = true := rfl
  have size : p.request.method.allocation n = some n := by change p.method.allocation n = _; rw [map]; rfl
  rw [ite_eq_left callable,size]
  dsimp only
  rw [species_nonarray,create,ite_eq_right (Nat.not_le_of_lt tooBig)]
  rfl

theorem conversion_failed (fail : convert p p.initial p.receiver.size.raw = some (.typeError,t)) :
    ArrayCallback.Executes (ops p) p.initial p.request ⟨.typeError,t,[]⟩ := by
  apply ArrayCallback.Executes.typeError
  have boxed : ArraySearch.toObject (ops p).base p.initial p.request.receiver =
    some (.normal source,p.initial) := rfl
  have hit : (ops p).base.get p.initial source lengthKey =
    some (.normal p.receiver.size.raw,p.initial) := get_iff.mp (own_length p)
  have failed : (ops p).base.convert p.initial p.receiver.size.raw = _ := fail
  rw [ArrayCallback.prepare,boxed]
  dsimp only [Option.bind,Outcome.bind]
  rw [hit]
  dsimp only [Option.bind,Outcome.bind]
  rw [failed]

theorem two_writes_before_type_error {a b u out y}
    (box : p.receiver.size = .boxed a b none)
    (first : (conversions p).call p.initial (.object expected) (.object control) [] = some out)
    (later : (conversions p).get out.2 control Conversion.toStringKey =
      some (.normal (.object repeated),u))
    (second : (conversions p).call u (.object repeated) (.object control) [] = some y) :
    ArrayCallback.Executes (ops p) p.initial p.request ⟨.typeError,y.2,[]⟩ ∧
    (∃ w, Set IteratorCells.invoke p.initial global p.firstKey (flag a)
      (.object global) p.initial.nodes.length (.normal true,w) ∧ out = returning w none) ∧
    ∃ w, Set IteratorCells.invoke u global p.secondKey (flag b)
      (.object global) u.nodes.length (.normal true,w) ∧ y = returning w none := by
  obtain ⟨w,write,e,_⟩ := first_set box first
  refine ⟨conversion_failed ?_,⟨w,write,e⟩,second_set box second⟩
  rw [box]
  exact two_objects box first later second
end JsProof.Test262.ArrayPrepare
