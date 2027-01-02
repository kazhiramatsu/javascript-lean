import JModelUint8Gate
import FlowConstructorCheckNew

/-!
Distinguish static non-construction, premature rejection of non-string
inputs, and detachment before or during the first options getter.
Keep the order of the two observable detachment logs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8GuardCases
open Test262 Test262.Uint8Guard Objects
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
variable {m : Uint8Guard.Method} {n : Nat} {q : Hook} {s : Values.Text}

def Construct (m : Uint8Guard.Method) :=
  ConstructorCheck.Trace (ConstructorCheck.helper (.method m.entry)) 0 false 0 ∧
  ¬ Constructors.Constructible (.method m.entry) ∧
  ∀ now start, ConstructorCheck.Trace
    (ConstructorCheck.attempt MethodExtensions.edition26 now m.attempt) start () start

theorem construct_iff : Construct m ↔ Attempted m := by
  rw [Construct,ConstructorCheck.trace_iff,ConstructorCheck.helper_iff]
  exact ⟨fun ⟨⟨probe,_⟩,invalid,run⟩ =>
    ⟨probe,invalid,fun now i => ConstructorCheck.attempt_trace.mp (run now i)⟩,
    fun h => ⟨⟨h.probe,rfl⟩,h.missing,fun now i => ConstructorCheck.attempt_trace.mpr (h.effect now i)⟩⟩

def Wrong (m : Uint8Guard.Method) (n : Nat) (hook : Hook) :=
  ∀ receiver, Ends (Uint8Gate.prepare (realm n hook) m receiver badString (optionArg hook))
    (fresh n hook) .typeError (fresh n hook)

theorem wrong_iff : Wrong m n q ↔ untouched m n q :=
  forall_congr' fun _ => Uint8Gate.exact_iff

def Direct (m : Uint8Guard.Method) (n : Nat) (s : Values.Text) :=
  Ends (Uint8Gate.prepare (realm n .absent) m target (m.argument s) .undef)
    (closed n .absent [.detached]) .typeError (closed n .absent [.detached])

def During (m : Uint8Guard.Method) (n : Nat) (s : Values.Text) :=
  Ends (Uint8Gate.prepare (realm n .detach) m target (m.argument s) (.object 0))
    (fresh n .detach) .typeError (closed n .detach [access,.detached])

def Following (m : Uint8Guard.Method) (n : Nat) (s : Values.Text) :=
  Ends (Uint8Gate.prepare (realm n .observe) m target (m.argument s) (.object 0))
    (closed n .observe [.detached]) .typeError (closed n .observe [.detached,access])

def Detach (m : Uint8Guard.Method) (n : Nat) (s : Values.Text) :=
  (∀ hook, Ends (ImmutableMachine.put Uint8Guard.State.detach)
    (fresh n hook).extra () (closed n hook [.detached]).extra) ∧
  match m with
  | .toBase64 => During m n s ∧ Following m n s
  | .setFromBase64 => Direct m n s ∧ During m n s
  | _ => Direct m n s

def Evidence : Uint8Guard.Program → Prop
  | .construct m _ => Construct m
  | .rejectString m n => Wrong m n .absent ∧ (m.base64 = true → Wrong m n .poison)
  | .detached m xs s => Detach m xs.length s

theorem evidence_iff {p : Uint8Guard.Program} : Evidence p ↔ Effects p := by
  cases p with
  | construct => exact construct_iff
  | rejectString => exact and_congr wrong_iff (forall_congr' fun _ => wrong_iff)
  | detached m xs text =>
    refine and_congr (forall_congr' fun _ => ImmutableMachine.update) ?_
    cases m with
    | toBase64 | setFromBase64 => exact and_congr Uint8Gate.exact_iff Uint8Gate.exact_iff
    | _ => exact Uint8Gate.exact_iff

end JsProof.JSCert.Registered.Uint8GuardCases
