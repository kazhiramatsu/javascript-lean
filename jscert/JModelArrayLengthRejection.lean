import JModelArrayLengthEffects
import Test262ArrayLengthRestore

/-!
The two descriptor entry points in this realm reach the same underlying
length decision. A reported TypeError is a Boolean refusal, not a
conversion error. Both entry points retain the same partially updated
heap. The plural entry point gathers the bag first.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.LengthRestore
open Test262 Test262.ArrayLengthRestore
open ArrayLengthVM
open Objects Objects.Arrays
open Assign (lengthKey)
variable {o : Object} {n : Nat} {z : Memory} {many : Bool}

def single := SetLength.Request.define .object (.object 3)

theorem value_decision {out : Outcome Unit Bool} :
    Run (applyFields ops 1 (Barrier.rhs n)) (world o n) out ↔
      SetLength.Commits ops.rangeProto 1 (Barrier.rhs n) (.ofNat n) (.ofNat n) (world o n) out := by
  rw [run_iff,apply_effect,← SetLength.commit_iff]
  rfl

theorem refused_iff :
    Run (invoke ops 1 single) (world o n) (.typeError,z) ↔
      Run (applyFields ops 1 (Barrier.rhs n)) (world o n) (.normal false,z) := by
  have converted : Properties.toDescriptor ops.descriptor (world o n) (world o n).nodes.length
      (.object 3) = some (.normal (Barrier.rhs n),world o n) := rfl
  rw [reported]
  constructor
  · rintro ⟨raw,step,eq⟩
    rw [run_iff,underlying_effect,single,SetLength.underlying,converted] at step
    have fields : Run (applyFields ops 1 (Barrier.rhs n)) (world o n) raw := by
      rw [run_iff,apply_effect]
      exact step
    have decide := value_decision.mp fields
    cases decide with
    | rangeError => cases eq
    | @resized obj old w same node len =>
      unfold SetLength.store at eq fields
      cases update : changeSize obj old w (Barrier.rhs n) (RegExpSplit.uint (.ofNat n)) with
      | mk flag after =>
        rw [update] at eq fields
        cases flag <;> cases eq
        exact fields
  · intro run
    rw [run_iff,apply_effect] at run
    refine ⟨(.normal false,z),?_,rfl⟩
    rw [run_iff,underlying_effect,single,SetLength.underlying,converted]
    exact run

def Denied (many : Bool) (o : Object) (n : Nat) (z : Memory) :=
  let h := world o n
  (many = true → h.node 4 = some bag ∧
    Gather ops.descriptor h.nodes.length 4 h bag.ownKeys (.normal [(lengthKey,Barrier.rhs n)],h)) ∧
  Run (applyFields ops 1 (Barrier.rhs n)) h (.normal false,z) ∧
  Run (invoke ops 1 single) h (.typeError,z)

theorem denied_iff : Denied many o n z ↔ ArrayLengthRestore.Rejected many o n z := by
  cases many with
  | false =>
    constructor
    · exact fun ok => invoked_iff.mp ok.2.2
    · intro ok
      have call := (invoked_iff (ops:=ops) (i:=1) (r:=single) (h:=world o n)).mpr ok
      exact ⟨fun bad => (nomatch bad),refused_iff.mp call,call⟩
  | true =>
    constructor
    · intro ok
      obtain ⟨node,all⟩ := ok.1 rfl
      exact ⟨node,gather_iff.mp all,applied_iff.mp ok.2.1,rfl⟩
    · rintro ⟨node,all,done,_⟩
      have decided := (applied_iff (ops:=ops)).mpr done
      exact ⟨fun _ => ⟨node,gather_iff.mpr all⟩,decided,refused_iff.mpr decided⟩

theorem both (ok : Denied many o n z) (other : Bool) :
    Denied other o n z := by
  exact ⟨fun _ => ⟨rfl,gather_iff.mpr (Properties.collect_iff.mp rfl)⟩,ok.2⟩

theorem outcome {other : Bool} {t : Memory}
    (ok : Denied many o n z) (second : Denied other o n t) : t = z :=
  congrArg Prod.snd (unique second.2.1 ok.2.1)

end JsProof.JSCert.Registered.LengthRestore
