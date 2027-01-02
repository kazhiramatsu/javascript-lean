import JModelPrefixFrame

/-!
Both sides run in order on the same heap. A successful comparison
returns the exact number, distinguishing the two zeros while preserving
the model's single NaN case.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.NumberPrefix
open Test262 Test262.NumericPrefix
open Values (Number Text Datum)
open Objects (Heap)
open Flow (Plan Runs System)
variable {S Q R : Type} {ops : Objects.Strings.Ops S} {sys : System (Heap S) Q R}
  {h t : Heap S} {p : Policy} {n : Number} {e : Expected} {q : Probe}
  {qs : List Probe} {ys : List Number}

def expectedPlan (ops : Objects.Strings.Ops S) (p : Policy) :
    Expected → Plan (Heap S) Q R Number
  | .number n => .done n
  | .call c => call ops p c

theorem expected_iff (same : ops.codec = flat.codec) :
    Runs sys (expectedPlan ops p e) h n t ↔ e.Effect p n ∧ h = t := by
  cases e with
  | number => exact Runs.done_iff
  | call => exact call_iff same

def compare (ops : Objects.Strings.Ops S) (p : Policy) (q : Probe) :
    Plan (Heap S) Q R Number :=
  (call ops p q.actual).bind fun x => (expectedPlan ops p q.expected).bind fun y =>
    (Flow.ObjectEffect.require (x.sameValue y)).bind fun _ => .done x

def Answer (p : Policy) (q : Probe) (n : Number) :=
  q.actual.Effect p n ∧ q.expected.Effect p n

theorem compare_iff (same : ops.codec = flat.codec) :
    Runs sys (compare ops p q) h n t ↔ Answer p q n ∧ h = t := by
  rw [compare,Runs.bind_iff]
  constructor
  · rintro ⟨x,u,a,rest⟩
    obtain ⟨first,rfl⟩ := (call_iff same).mp a
    obtain ⟨y,b,second,post⟩ := Runs.bind_iff.mp rest
    obtain ⟨next,rfl⟩ := (expected_iff same).mp second
    obtain ⟨⟨⟩,_,check,done⟩ := Runs.bind_iff.mp post
    obtain ⟨equal,rfl⟩ := Flow.ObjectEffect.require_iff.mp check
    have eq : x = y := of_decide_eq_true equal
    cases eq
    cases done
    exact ⟨⟨first,next⟩,rfl⟩
  · rintro ⟨⟨first,second⟩,rfl⟩
    exact ⟨_,_,(call_iff same).mpr ⟨first,rfl⟩,Runs.bind_iff.mpr
      ⟨_,_,(expected_iff same).mpr ⟨second,rfl⟩,Runs.bind_iff.mpr
        ⟨(),_,Flow.ObjectEffect.require_iff.mpr ⟨decide_eq_true rfl,rfl⟩,.done⟩⟩⟩

theorem universal (ok : Answer NumericPrefix.reject q n) (p : Policy) :
    Answer p q n := by
  obtain ⟨first,second⟩ := ok
  refine ⟨Invoked.every first p,?_⟩
  cases eq : q.expected with
  | number => rw [eq] at second; exact second
  | call => rw [eq] at second; exact Invoked.every second p

end JsProof.JSCert.Registered.NumberPrefix
