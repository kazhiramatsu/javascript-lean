import Test262ArrayFlatLikeRealm

/-!
LengthOfArrayLike can fail in Get, exotic @@toPrimitive, the ordinary
numeric-hint fallback or ToNumber on Symbol. Unsupported conversions yield
no result. Every accepted error is shown to precede allocation and mapping.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatLike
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

open Compound.ArithmeticNumber (sum product)
open ArrayFlat (Term Reads Reply)
open ArrayFlatSpecies.Read (arrayTerm)
open ArrayAt.Read (series)
open IteratorBuild.Read (equal)
open IteratorMutate (increment)

def keyFor : Fault → Key
  | .number => Conversion.valueOfKey
  | .text => Conversion.toStringKey
  | .special => .symbol Symbols.Constant.toPrimitive.id
  | _ => lengthKey

def Fault.receiver (h : Memory) : Fault → ObjectId × Memory
  | .symbol => h.allocate (plain.put lengthKey (.fresh (.symbol (100+h.nodes.length))))
  | .read => h.allocate (plain.put lengthKey (.accessor (some sizeGetter) none true true))
  | f =>
    let (i,t) := h.allocate (plain.put (keyFor f) (.fresh (.object poison)))
    t.allocate (plain.put lengthKey (.fresh (.object i)))

def Fault.getter (f : Fault) (i : Nat) : Calls State := fun fn self args h =>
  if f = .read ∧ fn = sizeGetter ∧ self = .object i ∧ args = [] then
    ArrayCopy.raise ArrayCopy.testProto h
  else IteratorCells.invoke fn self args h

def Fault.conversion (f : Fault) : Conversion.Operations State :=
  {ArrayFlat.numbers.conversion with
    callable := fun _ fn => decide (fn = .object ArrayFlat.valueFn ∨ fn = .object poison)
    call := fun h fn self args => do
      let .object i := self | none
      let o ← h.node i
      guard (decide (o.own (keyFor f) = some (.fresh (.object poison))))
      if fn = .object ArrayFlat.valueFn then
        guard (decide (f = .text ∧ args = []))
        return (.normal self,h)
      guard (decide (fn = .object poison))
      let hint := [Conversion.Exotic.argument (some .number)]
      guard (decide (args = if f = .special then hint else []))
      return ArrayCopy.raise ArrayCopy.testProto h}

def Fault.numbers (f : Fault) := {ArrayFlat.numbers with conversion:=f.conversion}

def Fault.convert (f : Fault) (h : Memory) (v : V) :=
  (Objects.Strings.toNumber f.numbers h v).map (Outcome.map ArraySearch.truncate)

def Fault.ops (f : Fault) (i : Nat) :=
  engine (ArraySearch.ordinary (f.getter i) ArrayBorrow.box f.convert) mapped

theorem conversion_checked {f : Fault} {h v out} (ok : f.convert h v = some out) :
    ∃ step, Objects.Strings.Coerced f.numbers h v .number f.numbers.codec.asNumber step ∧
      step.map ArraySearch.truncate = out := by
  obtain ⟨step,hit,eq⟩ := Assign.map_some ok
  exact ⟨step,Objects.Strings.coerce_iff.mp hit,eq⟩

theorem fallback {h : Memory} {i : Nat} {o : Object}
    (node : h.node i = some o)
    (installed : o.own Conversion.toStringKey = some (.fresh (.object poison))) :
    Fault.text.conversion.call h (.object ArrayFlat.valueFn) (.object i) [] =
      some (.normal (.object i),h) := by
  exact repack node (repack (GeneratorMeta.entrust (decide_eq_true installed)) rfl)

def Reject.run (h : Memory) (r : Reject) : Option Memory := do
  let (i,t) := r.fault.receiver h
  let u ← enter t
  let (status,z) ← Objects.ArrayFlat.measure (r.fault.ops i) u i
  guard (decide (z.extra.bad = false))
  match status with
  | .typeError => guard (!r.harness)
  | .throwValue e => guard (r.harness && freshError z e ArrayCopy.testProto)
  | .normal _ => none
  return z

def Reject.Done (h : Memory) (r : Reject) (z : Memory) :=
  let (i,t) := r.fault.receiver h
  ∃ u result, Entered t u ∧ z.extra.bad = false ∧ ArrayFlat.Agrees r.harness z result ∧
    ∀ width fuel, Objects.ArrayFlat.Executes (r.fault.ops i) width fuel u (request i) (result,z)

theorem rejected {h r z} (ok : Reject.run h r = some z) : r.Done h z := by
  obtain ⟨u,called,ok⟩ := unpack ok
  obtain ⟨⟨status,_⟩,measure,ok⟩ := unpack ok
  obtain ⟨_,good,ok⟩ := unpack ok
  let i := (r.fault.receiver h).1
  cases status with
  | typeError =>
    obtain ⟨_,classOf,ok⟩ := unpack ok
    cases ok
    refine ⟨u,.typeError,entered called,of_decide_eq_true (guarded good),
      ArrayFlat.caught (guarded classOf),?_⟩
    intro width fuel
    apply Objects.ArrayFlat.invoke_iff.mp
    change Objects.ArrayFlat.start (r.fault.ops i) width fuel _ i u = _
    exact Outcome.error measure _
  | throwValue e =>
    obtain ⟨_,classOf,ok⟩ := unpack ok
    cases ok
    refine ⟨u,.throwValue e,entered called,of_decide_eq_true (guarded good),
      ArrayFlat.caught (guarded classOf),?_⟩
    intro width fuel
    apply Objects.ArrayFlat.invoke_iff.mp
    change Objects.ArrayFlat.start (r.fault.ops i) width fuel _ i u = _
    exact Objects.ArrayFlat.length_first measure
  | normal => cases ok
end JsProof.Test262.ArrayFlatLike
