import Test262ArrayNeedleRead

/-!
Reserve slots for the result and the nested array before evaluating
arguments. Every new Object() allocates outside these slots. The two
Array constructors both resolve Array.prototype in the current heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayNeedle
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum number Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal wrappers)
open IteratorCells.Read (binding value)
open IteratorCells.Id (root source control expected arrayProto arrayCtor objectCtor)
open Assign (lengthKey indexKey)
open ArrayThis (checkedField checked_get)
open ArrayThis.Read (returned)
open ArrayDelete.Read (location)
open ArraySearch (Method Request)
open ArraySearch.Gap (Replayed Accounted)
open ArrayHost (methodName methodRef ops plain_ops)
open ArrayZero (arrayText joinId intrinsic)
open Compound.ArithmeticNumber (quotient)

def prototype : Object :=
  let o := IteratorCells.arrayPrototype.put (key "indexOf")
    (.data (.object (methodRef .indexOf)) true false true)
  let o := o.put (key "lastIndexOf") (.data (.object (methodRef .lastIndexOf)) true false true)
  let o := o.put Conversion.toStringKey (.data (.object arrayText) true false true)
  o.put ArrayJoin.joinKey (.data (.object joinId) true false true)

def initial : Memory :=
  let h := (ArrayHost.base plain).setNode arrayProto prototype
  let h := ((h.allocate plain).2.allocate plain).2
  let h := ((h.allocate ArrayHost.freshFn).2.allocate ArrayHost.freshFn).2
  (h.allocate ArrayHost.freshFn).2

def constructed (h : Memory) (i : ObjectId) (args : List V) : Option Memory := do
  guard (checkedField h arrayCtor (key "prototype") (.object arrayProto))
  let _ ← h.node i
  return h.setNode i (← Arrays.construct (some arrayProto) args)

def Ratio.eval (x : Ratio) : Option Number :=
  (quotient x.left x.right).map Number.negate

inductive Locals where
  | simple
  | nested
  | mixed (returns one : Datum) (scalar : Number)

def literalObject : Object :=
  plain.put Conversion.toStringKey (.fresh (.object expected))

def Context.start : Context → Option (Locals × Memory)
  | .simple => some (.simple,initial)
  | .nested s => do
    return (.nested,← constructed initial control [.primitive (.text s)])
  | .mixed ret n ratio => do
    let x ← ratio.eval
    return (.mixed ret n x,(initial.setNode control literalObject).setNode expected ArrayHost.freshFn)

variable {h t : Memory} {i : ObjectId} {xs : List V} {r : Ratio} {x : Number}

theorem array_created (ok : constructed h i xs = some t) :
    Get IteratorCells.invoke h arrayCtor (key "prototype") (.object arrayCtor) h.nodes.length
      (.normal (.object arrayProto),h) ∧
    ∃ o, Arrays.Constructs (some arrayProto) xs (some o) ∧ t.node i = some o ∧
      ∀ j, j ≠ i → t.node j = h.node j := by
  obtain ⟨_,seen,rest⟩ := unpack ok
  obtain ⟨_,live,rest⟩ := unpack rest
  obtain ⟨_,made,done⟩ := unpack rest
  cases done
  exact ⟨checked_get (guarded seen),_,Arrays.construct_iff.mp made,
    Heap.node_setNode live _,fun _ other => Heap.node_setNode_other _ other _⟩

theorem ratio_evaluated (ok : r.eval = some x) :
    ∃ q, quotient r.left r.right = some q ∧ x = q.negate := by
  obtain ⟨q,yes,rfl⟩ := Assign.map_some ok
  exact ⟨q,yes,rfl⟩

theorem nested_item (s : Text) :
    ∃ h, Context.start (.nested s) = some (.nested,h) ∧
      h.node control = some (Arrays.build (some arrayProto) 1 [some (.primitive (.text s))]) ∧
      h.node source = some plain ∧ source ≠ control :=
  ⟨_,rfl,rfl,rfl,by decide⟩

set_option exponentiation.threshold 4096 in
theorem signed_quotients :
    quotient (.ofNat 1) .posZero = some .posInfinity ∧
    quotient (.ofNat 1) .negZero = some .negInfinity := ⟨rfl,rfl⟩
end JsProof.Test262.ArrayNeedle
