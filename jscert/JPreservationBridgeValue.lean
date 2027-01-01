import JPreservationSeriesAppend
import Test262CompletionsValue

/-!
Connect the actual Test262 Edition 16 completion algebra to the ES5
operators of JSCert. The value slot cannot identify empty with undefined.
These equations compare records. They do not assert reachability of
every record, such as a throw without a payload.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


def scalar (v : Scalar) : T := .val (.primitive v.datum)

def slot : Option Scalar → T
  | none => emptyRV
  | some v => scalar v

def target : Option String → T
  | none => emptyLab
  | some k => .node "label_string" [text k]

def encode (x : Completions.Completion) : T :=
  match x.kind with
  | .normal => result "normal" (slot x.value)
  | .thrown => result "throw" (slot x.value)
  | .stop k => result "break" (slot x.value) (target k)
  | .next k => result "continue" (slot x.value) (target k)

def observe (r : T) := if r.atN 1 == emptyRV then undef else r.atN 1

theorem same_scalar (x y : Scalar) : scalar x = scalar y ↔ x.datum = y.datum := by
  exact ⟨fun eq => Objects.Value.primitive.inj (T.val.inj eq),
    fun eq => congrArg (fun v => T.val (.primitive v)) eq⟩

theorem slot_value (x : Completions.Completion) : (encode x).atN 1 = slot x.value := by
  obtain ⟨k,v⟩ := x
  cases k <;> cases v <;> rfl

theorem is_normal (x : Completions.Completion) :
    ((encode x).atN 0).tag = "restype_normal" ↔ x.kind = .normal := by
  obtain ⟨k,v⟩ := x
  cases k <;> simp [encode,result,atom,T.tag,T.atN,T.args]

theorem observed (x : Completions.Completion) : observe (encode x) = scalar x.asValue := by
  rw [observe,slot_value]
  obtain ⟨k,v⟩ := x
  cases v <;> rfl

theorem update (x : Completions.Completion) (previous : Option Scalar) :
    encode (x.fill previous) = Sequence.fill (slot previous) (encode x) := by
  obtain ⟨k,v⟩ := x
  cases k <;> cases v <;> cases previous <;> rfl

theorem append (x y : Completions.Completion) :
    encode (Completions.append x y) =
      if ((encode x).atN 0).tag = "restype_normal"
      then Sequence.fill ((encode x).atN 1) (encode y) else encode x := by
  rw [Completions.append,slot_value]
  split
  · next eq => rw [ite_eq_left ((is_normal x).mpr eq),update]
  · next ne => rw [ite_eq_right (fun eq => ne ((is_normal x).mp eq))]

theorem finalize (prior last : Completions.Completion) :
    encode (Completions.cleanup prior last) =
      Sequence.fill undef (Control.carry (encode prior) (encode last)) := by
  rw [Completions.cleanup,Control.carry]
  split
  · next eq =>
      rw [ite_eq_left ((is_normal last).mpr eq)]
      exact update _ (some .undef)
  · next ne =>
      rw [ite_eq_right (fun eq => ne ((is_normal last).mp eq))]
      exact update _ (some .undef)

theorem protected_iff (x : Completions.Completion) :
    encode x.withUndefined = encode x ↔ x.value.isSome = true := by
  obtain ⟨k,v⟩ := x
  cases v with
  | none =>
    refine ⟨fun eq => ?_,fun bad => by cases bad⟩
    have same := congrArg (fun t : T => t.atN 1) eq
    change (encode _).atN 1 = (encode _).atN 1 at same
    rw [slot_value,slot_value] at same
    cases same
  | some _ => exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem cleanup_iff (prior last : Completions.Completion) :
    encode (Completions.cleanup prior last) = Control.carry (encode prior) (encode last) ↔
      (if last.kind = .normal then prior else last).value.isSome = true := by
  rw [Completions.cleanup,Control.carry]
  split
  · next eq => rw [ite_eq_left ((is_normal last).mpr eq),protected_iff]
  · next ne => rw [ite_eq_right (fun eq => ne ((is_normal last).mp eq)),protected_iff]

end JsProof.JSCert.Typed.Invariant.Script.Comparison
