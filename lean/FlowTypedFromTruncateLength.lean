import FlowClassLinearScope
import FlowClassStringConvert
import FlowTypedPrimitive
import ObjectArraySetLengthCalls

/-! Setting length on an ordinary array. Check writability, convert the
input twice with the intervening effects, and fetch the current length
only after the range check. A failed range check allocates in the
realm selected by the setter. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ArrayLengthWrite
open Linear (Code machine effect effect_of_implements fetch lookup_eq)
open Objects (Heap ObjectId)
open Objects.Arrays
open Objects.Assign (lengthKey)
open Objects.RegExpSplit (uint)
open Test262.TypedPrimitiveComposition (after after_effect)
open Values (Number)
variable {S : Type} {h t : Heap S} {m : Coercion.Methods S Empty Empty}
  {ops : SetLength.Methods S} {i : ObjectId} {v : Objects.Value} {r : Objects.Completion Bool}

def commit (proto i : ObjectId) (v : Objects.Value) (x y : Number) :
    Code (Heap S) (Objects.Completion Bool) :=
  if SetLength.compare x y then .read fun h =>
    fetch (h.node i) fun o =>
      fetch (lengthOf o) fun size =>
        let result := changeSize o size.1 size.2 {value:=some v} (uint x)
        .write (h.setNode i result.2) (.done (.normal result.1))
  else Linear.emit (SetLength.range proto)

theorem commit_effect (proto i : ObjectId) (v : Objects.Value) (x y : Number) (h : Heap S) :
    effect (commit proto i v x y) h = SetLength.commit proto i {value:=some v} x y h := by
  rw [commit,SetLength.commit]
  cases SetLength.compare x y with
  | false => rfl
  | true =>
    rw [ite_eq_left (Eq.refl true),ite_eq_left (Eq.refl true),effect]
    apply lookup_eq
    intro o
    apply lookup_eq
    rintro ⟨n,w⟩
    rfl

def applyValue (m : Coercion.Methods S Empty Empty) (ops : SetLength.Methods S)
    (i : ObjectId) (v : Objects.Value) : Code (Heap S) (Objects.Completion Bool) :=
  after (PatternActions.number m ops.numbers v) fun first =>
    after (PatternActions.number m ops.numbers v) fun second =>
      commit ops.rangeProto i v first second

theorem apply_effect (ok : Coercion.Models machine m ops.numbers.conversion)
    (i : ObjectId) (v : Objects.Value) (h : Heap S) :
    effect (applyValue m ops i v) h =
      SetLength.apply ops.numbers ops.rangeProto i {value:=some v} h := by
  have number := effect_of_implements (PatternActions.number_iff ok v)
  rw [applyValue,SetLength.apply]
  dsimp only
  exact after_effect (number h)
    (fun first t => after_effect (number t) (fun second g => commit_effect _ _ _ first second g))

def set (m : Coercion.Methods S Empty Empty) (ops : SetLength.Methods S)
    (i : ObjectId) (v : Objects.Value) : Code (Heap S) (Objects.Completion Bool) :=
  .read fun h => fetch (h.node i) fun o =>
    match o.own lengthKey with
    | some (.data _ w false false) =>
      if w then applyValue m ops i v else .done (.normal false)
    | _ => .blocked "missing array length"

theorem set_effect (ok : Coercion.Models machine m ops.numbers.conversion)
    (i : ObjectId) (v : Objects.Value) (h : Heap S) :
    effect (set m ops i v) h = SetLength.set ops i v h := by
  rw [set,effect,SetLength.set]
  apply lookup_eq
  intro o
  cases o.own lengthKey with
  | none => rfl
  | some d =>
    cases d with
    | accessor => rfl
    | data _ w e c =>
      cases e with
      | true => rfl
      | false =>
        cases c with
        | true => rfl
        | false =>
          cases w with
          | false => rfl
          | true => exact apply_effect ok i v h

theorem set_iff (ok : Coercion.Models machine m ops.numbers.conversion) :
    VM.Trace Linear.expansion (VM.start (set m ops i v) h) (VM.start (.done r) t) ↔
      SetLength.Sets ops i v h (r,t) := by
  rw [Linear.trace_iff,set_effect ok,SetLength.set_iff]

end JsProof.Flow.ArrayLengthWrite
