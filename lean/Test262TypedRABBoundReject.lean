import Test262TypedRABBoundNumber

/-!
Translate each RangeError assertion to the existing region rule.
If the offset is misaligned, the count syntax is still evaluated at
the call site but its ToIndex operation is skipped. An aligned call
compares its extent to current byte length, never the maximum.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABBound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrays.Region (Input Constructed Fault)
open TypedArrayStates (targetId bufferId)
open TypedCtorBuffer (Argument Call State Backing)
open TypedCtorBuffer (start)
open DataViews (toIndex)
open TypedArrays.Entry (Enter)

namespace Attempt

def lengthOK (q : Attempt) (w : Nat) :=
  match q.count with
  | some v => v.admitted w
  | none => true

def exceeds (q : Attempt) (w n : Nat) : Bool :=
  let o := q.offset.value w
  match q.count with
  | some f => decide (n < o + f.value w*w)
  | none => decide (n < o)

def rejects (q : Attempt) (w n : Nat) :=
  q.offset.admitted w && q.lengthOK w &&
    (decide (q.offset.value w % w ≠ 0) || q.exceeds w n)

def cause (q : Attempt) (w : Nat) : Fault :=
  if q.offset.value w % w ≠ 0 then .misaligned
  else match q.count with
    | none => .offsetRange
    | some _ => .capacity

structure Applies (q : Attempt) (e : Element) (n : Nat) : Prop where
  initial : ∀ target, Enter (some target) (.object bufferId) (.ok (.input bufferId))
  first : q.offset.Denotes e.bytes (q.offset.value e.bytes)
  countExpression : ∀ x, q.count = some x → x.Denotes e.bytes (x.value e.bytes)
  argument : (q.call e.bytes).Converted e (backing n)
  outcome : Constructed (input q e n) targetId (live n)
    (.error (q.cause e.bytes),live n)
  error : (q.cause e.bytes).error = .rangeError

variable {q : Attempt} {e : Element} {n : Nat}

theorem length {x} (yes : q.lengthOK e.bytes = true) (is : q.count = some x) :
    x.Denotes e.bytes (x.value e.bytes) := by
  rw [lengthOK,is] at yes
  exact Form.denotes yes

theorem rejected (ok : q.rejects e.bytes n = true) : q.Applies e n := by
  obtain ⟨both,bad⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨offsetOK,countOK⟩ := Bool.and_eq_true_iff.mp both
  have checked := JsProof.Test262.TypedRABBound.offset offsetOK n
  refine ⟨fun _ => .object,Form.denotes offsetOK,fun _ => length countOK,
    Call.converted _ _ _,?_,?_⟩
  · by_cases good : q.offset.value e.bytes % e.bytes = 0
    · rw [cause,ite_eq_right (fun no => no good)]
      have invalid : q.exceeds e.bytes n = true := by
        rw [decide_eq_false (show ¬ q.offset.value e.bytes % e.bytes ≠ 0 from fun no => no good)]
          at bad
        exact bad
      apply Constructed.aligned checked good
      cases count : q.count with
      | none =>
        rw [exceeds,count] at invalid
        have absent : (input q e n).count = none := by
          unfold input Call.input call
          rw [count];rfl
        exact .omitted absent (.failed rfl (.outside (by intro no; cases no) (of_decide_eq_true invalid)))
      | some x =>
        rw [exceeds,count] at invalid
        have supplied : (input q e n).count = some ((Argument.number
            (.ofNat (x.value e.bytes))).coerce e) := by
          unfold input Call.input call
          rw [count];rfl
        have converted := (length countOK count).result.2
        have cast : Argument.coerce e (.number (.ofNat (x.value e.bytes))) (live n) =
            (.ok (x.value e.bytes),live n) := congrArg (fun v => (v,live n)) converted
        exact .supplied supplied cast (.failed rfl (.excessive (of_decide_eq_true invalid)))
    · rw [cause,ite_eq_left good]
      exact .misaligned checked good
  · unfold cause
    split
    · rfl
    · cases q.count <;> rfl

end Attempt
end JsProof.Test262.TypedRABBound
