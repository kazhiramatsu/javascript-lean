import Test262ArrayPrepareConversion

/-!
Two distinct writes survive even when both conversion methods return
objects. The callback method has not yet tested callability, probed a
numeric key or allocated a result array at either write.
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
variable {p : Call} {h t u : Memory} {out : Reply} {a b : Bool} {answer : Option Text}

theorem first_set (box : p.receiver.size = .boxed a b answer)
    (ran : (conversions p).call h (.object expected) (.object control) [] = some out) :
    ∃ w, Set IteratorCells.invoke h global p.firstKey (flag a) (.object global)
      h.nodes.length (.normal true,w) ∧ out = returning w none ∧
      ∃ i, out.1 = .normal (.object i) ∧ w.node i = none ∧ out.2.node i = some plain := by
  change conversionBody p h (.object expected) = some out at ran
  rw [conversionBody,box] at ran
  change (IteratorMutate.setValue h global p.firstKey (flag a)).bind
    (fun w => some (returning w none)) = some out at ran
  obtain ⟨w,write,eq⟩ := unpack ran
  cases eq
  exact ⟨w,IteratorMutate.assigned write,rfl,_,rfl,w.allocate_fresh plain,w.node_allocate plain⟩

theorem second_set (box : p.receiver.size = .boxed a b answer)
    (ran : (conversions p).call h (.object repeated) (.object control) [] = some out) :
    ∃ w, Set IteratorCells.invoke h global p.secondKey (flag b) (.object global)
      h.nodes.length (.normal true,w) ∧ out = returning w answer := by
  change conversionBody p h (.object repeated) = some out at ran
  rw [conversionBody,box] at ran
  change (IteratorMutate.setValue h global p.secondKey (flag b)).bind
    (fun w => some (returning w answer)) = some out at ran
  obtain ⟨w,write,eq⟩ := unpack ran
  exact ⟨w,IteratorMutate.assigned write,(Option.some.inj eq).symm⟩

theorem first_own (p : Call) :
    (conversions p).get p.initial control Conversion.valueOfKey =
      some (.normal (.object expected),p.initial) := rfl

theorem exotic_absent (p : Call) :
    (conversions p).get p.initial control (.symbol Symbols.Constant.toPrimitive.id) =
      some (.normal .undef,p.initial) := rfl

theorem ordered {u' : Outcome State (Option V)} (box : p.receiver.size = .boxed a b answer)
    (first : (conversions p).call p.initial (.object expected) (.object control) [] = some out)
    (second : Conversion.Attempts (conversions p) out.2 control Conversion.toStringKey u') :
    Conversion.Exotic.Converts (conversions p) Symbols.Constant.toPrimitive.id
      p.initial (some .number) (.object control) (Conversion.finish u') := by
  obtain ⟨_,_,_,i,eq,_,_⟩ := first_set box first
  have step := Conversion.Attempts.called (first_own p) rfl first
  have candidate : out.map Conversion.candidate = (.normal none,out.2) := by
    cases out with
    | mk c final => change c = _ at eq; cases eq; rfl
  rw [candidate] at step
  exact Conversion.Exotic.FromObject.fallback (exotic_absent p) rfl
    (.fallback step second)

theorem two_objects {y} (box : p.receiver.size = .boxed a b none)
    (first : (conversions p).call p.initial (.object expected) (.object control) [] = some out)
    (later : (conversions p).get out.2 control Conversion.toStringKey =
      some (.normal (.object repeated),u))
    (second : (conversions p).call u (.object repeated) (.object control) [] = some y) :
    convert p p.initial (.object control) = some (.typeError,y.2) := by
  obtain ⟨w,_,rfl⟩ := second_set box second
  have seq := ordered box first (Conversion.Attempts.called later rfl second)
  exact convert_iff.mpr ⟨_,.typeError seq,rfl⟩
end JsProof.Test262.ArrayPrepare
