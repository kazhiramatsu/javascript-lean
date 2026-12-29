import ObjectIteratorShiftLoop
import Test262IteratorRealmResult

/-! Array.isArray distinguishes the array iterator created by values()
from the array created by Iterator.prototype.toArray. The brand evidence
is attached to the two allocation rules. No structural test for a
property named length is used as a general array brand check. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorArrayResult
open Objects Values Iteration
open GeneratorMeta (V key guarded)
open IteratorRealms (home arrayId globalRead global_read GlobalRead Source)
open IteratorRealmResult (Collected)
open IteratorTrace (Memory Cell root arrayProto valuesFn)
open IteratorPlan (hidden staticRead static_get)

def shiftFn := home.nodes.length
def isArrayFn := shiftFn + 1
def initial : Memory :=
  let proto := (IteratorTrace.arrayObject.put (key "values") (hidden valuesFn)).put
    Shift.shiftKey (hidden shiftFn)
  let ctor := (IteratorPlan.ctorObject arrayProto (some IteratorShape.functionProto)).put
    (key "isArray") (hidden isArrayFn)
  let h := (home.setNode arrayProto proto).setNode arrayId ctor
  {h with nodes := h.nodes ++ [IteratorShape.ordinaryFunction,IteratorShape.ordinaryFunction]}

inductive Brand (h : Memory) (id : ObjectId) : Bool → Prop where
  | values {t xs} : Source t xs id h → Brand h id false
  | collected {t xs i} : Collected .main t i xs id h → Brand h id true

def inspectArray (h : Memory) (brand : Bool) : Option Bool → Bool
  | none => true
  | some want => globalRead h .main "Array" arrayId &&
      decide (staticRead h arrayId (key "isArray") = some (.object isArrayFn)) &&
      decide (brand = want)

def Inspected (h : Memory) (id : ObjectId) : Option Bool → Prop
  | none => True
  | some want => GlobalRead h .main "Array" arrayId ∧
      Shift.Read h arrayId (key "isArray") (.object isArrayFn) ∧ Brand h id want

theorem inspected {h id actual want} (brand : Brand h id actual)
    (ok : inspectArray h actual want = true) : Inspected h id want := by
  cases want with
  | none => trivial
  | some want =>
    obtain ⟨both,eq⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨lookup,method⟩ := Bool.and_eq_true_iff.mp both
    cases of_decide_eq_true eq
    exact ⟨global_read lookup,static_get (of_decide_eq_true method),brand⟩

def layout : Indexed.Layout := ⟨root,arrayProto⟩

def compareItems (h : Memory) (a : ObjectId) (xs : List Datum) (fuel : Nat) :
    Option (Indexed.World Cell) := do
  let (d,t) ← IteratorRealmResult.output h .main (xs.map Objects.Value.primitive)
  guard (decide (staticRead t a IteratorStream.iteratorKey = some (.object valuesFn)))
  let (j,u) := t.allocate {prototype := some IteratorStream.listProto}
  guard (decide (staticRead u j Keyed.Constructor.nextKey = some (.object IteratorStream.arrayNext)))
  Shift.drain layout shiftFn d fuel (Indexed.start u a .value)

def Compared (h : Memory) (a : ObjectId) (xs : List Datum) :=
  ∃ d t j u out, IteratorRealmResult.Output h .main (xs.map Objects.Value.primitive) d t ∧
    Shift.Read t a IteratorStream.iteratorKey (.object valuesFn) ∧
    t.allocate {prototype := some IteratorStream.listProto} = (j,u) ∧
    Shift.Read u j Keyed.Constructor.nextKey (.object IteratorStream.arrayNext) ∧
    Shift.Loop layout shiftFn d (Indexed.start u a .value) out

theorem compared {h a xs n out} (ok : compareItems h a xs n = some out) : Compared h a xs := by
  obtain ⟨⟨d,t⟩,allocated,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,values,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,method,ran⟩ := Assign.bind_some_iff.mp rest
  exact ⟨d,t,_,_,out,IteratorRealmResult.allocated allocated,
    static_get (of_decide_eq_true (guarded values)),rfl,
    static_get (of_decide_eq_true (guarded method)),Shift.loop ran⟩

end JsProof.Test262.IteratorArrayResult
