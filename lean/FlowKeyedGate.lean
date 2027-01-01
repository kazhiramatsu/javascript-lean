import FlowLinearGuard
import FlowSeries
import ObjectKeyedGate

/-!
A keyed collection method gates an arbitrary continuation on
the explicitly supplied receiver. Even when the continuation can
change all of the state, a failed gate returns the same state.
A continuation that blocks distinguishes rejection from admission.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedGate
open Objects Objects.Keyed Flow.Linear
variable {W S A : Type} {k : Keyed.Kind} {slots : Slots} {v : Objects.Value} {w : W}
  {next : ObjectId → Code W (Objects.Completion A)}


abbrev Trace {B : Type} (x : Code W B) (start : W) (a : B) (last : W) :=
  Flow.VM.Trace expansion (Flow.VM.start x start) (Flow.VM.start (.done a) last)

def invoke (slots : Slots) (k : Keyed.Kind) (receiver : Objects.Value)
    (next : ObjectId → Code W (Objects.Completion A)) : Code W (Objects.Completion A) :=
  match receiver with
  | .object id => if slots id = some k then next id else .done .typeError
  | _ => .done .typeError

theorem invoke_eq (slots : Slots) (k : Keyed.Kind) (v : Objects.Value)
    (h : Heap S) (next : ObjectId → Code (Heap S) (Objects.Completion A)) :
    effect (invoke slots k v next) h = enter slots k v h (fun i => effect (next i) h) := by
  cases v with
  | object i => rw [invoke,enter];split <;> rfl
  | _ => rfl

theorem accepted {i : ObjectId} (found : slots i = some k) :
    invoke slots k (.object i) next = next i := by
  rw [invoke,ite_eq_left found]

theorem rejected (miss : slot slots v ≠ some k) :
    invoke slots k v next = .done .typeError := by
  cases v with
  | object i => rw [invoke,ite_eq_right (show slots i ≠ some k from miss)]
  | _ => rfl

theorem type_error (miss : slot slots v ≠ some k) :
    Trace (invoke slots k v next) w .typeError w := by
  rw [rejected miss,Trace,trace_iff];rfl

theorem blocked_iff :
    (∀ cont : ObjectId → Code W (Objects.Completion A),
      Trace (invoke slots k v cont) w .typeError w) ↔ ¬ HasSlot slots k v := by
  constructor
  · rintro all ⟨id,rfl,found⟩
    have bad := all (fun _ => .blocked "entered method")
    rw [accepted found,Trace,trace_iff] at bad;cases bad
  · intro none _
    exact type_error (fun found => none (has_slot_iff.mp found))

theorem continue_iff {i : ObjectId} {answer : Objects.Completion A} {last : W}
    (found : slots i = some k) :
    Trace (invoke slots k (.object i) next) w answer last ↔ Trace (next i) w answer last := by
  rw [accepted found]

end JsProof.Test262.KeyedGate
