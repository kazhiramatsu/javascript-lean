import Test262TypedJoinDetachChange
import Test262TypedGetterObserve
import ObjectArrayIndex
import ObjectArrayJoin

/-!
ECMA-262 (2025) §23.1.3.18 on a typed view. The unshadowed length
is read via its inherited accessor. The separator operates on the small
conversion heap, then numeric keys use the new typed memory snapshot.
The two object stores have independent address maps, preserving the
receiver's element kind, byte offset and fixed/tracking status.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayJoinGrowth
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed)
open TypedJoin (fold)
open TypedJoinDetach (initial changed source)
open TypedArrayResize (format)

def layout (w : Witness) : TypedArrayStates.Layout :=
  ⟨w.view.element,w.view.offset,w.view.fixed⟩

def lengthValue (w : Witness) := TypedArrayBrands.number (w.length.getD 0)

theorem getLength (w : Witness) (n : Nat) (live : w.capacity = .live n) :
    TypedGetter.Returned (layout w) w.capacity .length (lengthValue w) := by
  cases w with
  | mk id view cap =>
    change cap = _ at live
    subst cap
    exact TypedArrayStates.inherited_getter (result:=.returned _) rfl

def ops (w : Witness) (a : Snapshot) (s : Text) : ArrayJoin.Ops Nat where
  base := { TypedJoin.base a with
    get := fun h i k =>
      if k = Assign.lengthKey then
        if i = w.id ∧ h.extra = 0 then some (Objects.Completion.normal (lengthValue w),h) else none
      else (TypedJoin.base a).get h i k
    convert := fun h v => match v with
      | .primitive (.number x) => some (.normal (ArraySearch.truncate x),h)
      | _ => none }
  text := (TypedJoinDetach.ops s a).text

variable {w : Witness} {a : Snapshot} {s : Text} {n : Nat}

theorem captured (length : w.length = some n) (small : n ≤ ArraySearch.limit) :
    ArrayJoin.measure (ops w a s) initial w.id = some (.normal n,initial) := by
  have got : (ops w a s).base.get initial w.id Assign.lengthKey =
      some (.normal (TypedArrayBrands.number n),initial) := by
    unfold ops
    dsimp only
    rw [ite_eq_left rfl,ite_eq_left (show w.id = w.id ∧ initial.extra = 0 from ⟨rfl,rfl⟩),lengthValue,length]
    rfl
  rw [ArrayJoin.measure,got]
  change some (Objects.Completion.normal (ArraySearch.toLength
    (ArraySearch.truncate (.ofNat n))),initial) = _
  rw [ArraySearch.length_nat small]

theorem advance (h : Heap Nat) (p : Plan) (acc : Text) {k : Nat}
    (small : k < Arrays.maxLength) :
    ArrayJoin.advance (ops w a s) p h k acc =
      ArrayJoin.advance (TypedJoinDetach.ops s a) p h k acc := by
  have getEq : (ops w a s).base.get h p.source (Assign.indexKey k) =
      (TypedJoinDetach.ops s a).base.get h p.source (Assign.indexKey k) := by
    unfold ops
    dsimp only
    rw [ite_eq_right (Arrays.indexKey_not_length small)]
    rfl
  have readEq : ArrayJoin.read (ops w a s) h p.source k =
      ArrayJoin.read (TypedJoinDetach.ops s a) h p.source k := by
    rw [ArrayJoin.read,getEq];rfl
  rw [ArrayJoin.advance,ArrayJoin.advance]
  cases ArrayJoin.lead p k acc with
  | none => rfl
  | some f =>
    dsimp only [Bind.bind,Option.bind]
    rw [readEq]

theorem lift {h k acc out work} {p : Plan}
    (trace : Visits (TypedJoinDetach.ops s a) p h k acc out work)
    (small : p.length ≤ Arrays.maxLength) :
    Visits (ops w a s) p h k acc out work := by
  induction trace with
  | done stop => exact .done stop
  | typeError bound step =>
    exact .typeError bound ((advance _ _ _ (Nat.lt_of_lt_of_le bound small)).trans step)
  | thrown bound step =>
    exact .thrown bound ((advance _ _ _ (Nat.lt_of_lt_of_le bound small)).trans step)
  | more bound step _ ih =>
    exact .more bound ((advance _ _ _ (Nat.lt_of_lt_of_le bound small)).trans step) ih
end JsProof.Test262.ArrayJoinGrowth
