import JModelImmutableMachine
import Test262Uint8Guard

/-!
The alphabet accessor runs first. A failed Get or invalid alphabet
prevents the second accessor, while a valid alphabet carries the heap
forward to the decoding or encoding option.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8Fields
open Test262 Test262.Uint8Guard Objects
open Flow.Linear (Code effect)
open AsyncMachine (Ends)

variable {S : Type} {s t : Heap S} {m : Uint8Guard.Method} {call : Calls S}
  {fuel i : Nat} {r : Objects.Completion Config}

def property (call : Calls S) (fuel i : Nat) (field : Key) :
    Code (Heap S) (Objects.Completion Objects.Value) :=
  .action (fun s => Objects.get call s i field (.object i) fuel) "option lookup"

def both (m : Uint8Guard.Method) (call : Calls S) (fuel i : Nat) :
    Code (Heap S) (Objects.Completion Config) :=
  (property call fuel i (key "alphabet")).bind fun value =>
    match Uint8Guard.next value with
    | .error e => .done e
    | .ok a => (property call fuel i (last m)).bind fun v => .done (finish m a v)

theorem both_eq (s : Heap S) :
    effect (both m call fuel i) s = objectOptions m call fuel i s := by
  rw [both,Flow.Linear.sequence,property,Flow.Linear.action,objectOptions]
  cases Objects.get call s i (key "alphabet") (.object i) fuel with
  | none => rfl
  | some pair =>
    obtain ⟨x,t⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases Uint8Guard.next x with
    | error => rfl
    | ok a =>
      rw [Flow.Linear.sequence,property,Flow.Linear.action]
      cases Objects.get call t i (last m) (.object i) fuel with
      | none => rfl
      | some pair => obtain ⟨_,_⟩ := pair; rfl

theorem reads : Ends (both m call fuel i) s r t ↔ Reads m call fuel i s (r,t) := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,both_eq,objectOptions_iff]

def options (m : Uint8Guard.Method) (call : Calls S) (fuel : Nat) (v : Objects.Value) :
    Code (Heap S) (Objects.Completion Config) :=
  if m.base64 then match v with
    | .primitive .undef => .done (.normal {})
    | .object i => both m call fuel i
    | _ => .done .typeError
  else .done (.normal {})

theorem options_eq (v : Objects.Value) (s : Heap S) :
    effect (options m call fuel v) s = Uint8Guard.options m call fuel v s := by
  unfold options Uint8Guard.options
  cases m.base64 with
  | false => rfl
  | true =>
    cases v with
    | primitive d => cases d <;> rfl
    | object => exact both_eq _
    | symbol => rfl

theorem options_iff :
    Ends (options m call fuel v) s r t ↔ Uint8Guard.options m call fuel v s = some (r,t) := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,options_eq]

end JsProof.JSCert.Registered.Uint8Fields
