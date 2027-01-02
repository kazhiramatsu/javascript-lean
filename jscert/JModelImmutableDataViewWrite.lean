import JModelImmutableDataViewRead

/-!
Translate the internal denial into the public exception. Neither
conversion nor the access continuation executes on the immutable path,
even when the continuation itself cannot complete.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableDataViewWrite
open Test262 Test262.TypedImmutableDataView Objects
open Objects.DataViews (Format Slot Access Conversions Operation Slots)
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open ImmutableDataViewGate (check permit hook converted effect_eq)
open DataViewFlow (Coerce)
variable {S : Type} {s t : S} {table : Slots} {guarded : Gate.Protected S}
  {x : Objects.Value} {op : Operation} {c : Conversions S} {r : Except DataViews.Error Objects.Value}

def perform (check : Code S (Except Gate.Reason Access))
    (resume : Access → Coerce S Objects.Value) : Coerce S Objects.Value :=
  check.bind fun
    | .ok access => resume access
    | .error fault => .done (.error fault.error)

theorem completed {resume : Access → DataViews.Conversion S Objects.Value} :
    Ends (perform (check table guarded x op c) (fun a => hook (resume a))) s r t ↔
      Gate.run resume (Gate.enter table guarded x op c s) = (r,t) := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,perform,Flow.Linear.sequence,
    check,effect_eq (converted _) (converted _)]
  cases Gate.enter table guarded x op c s with
  | mk answer last =>
    cases answer with
    | error => exact (Option.some.injEq _ _).to_iff
    | ok a =>
      change effect (hook (resume a)) last = _ ↔ _
      rw [hook,Flow.Linear.action,Option.some.injEq]
      rfl

def Safe (f : Format) :=
  ∀ (c : Conversions Memory) (idx : Coerce Memory Nat)
    (val : Coerce Memory Objects.Value) (out : Access → Coerce Memory Objects.Value),
    let gate := permit (slots true) (fun _ => locked true) Site.frozen.receiver ⟨true,f⟩ c idx val
    Ends gate (cleared f) (.error .immutable) (cleared f) ∧
    Ends (perform gate out) (cleared f) (.error .typeError) (cleared f)

theorem safe (f : Format) : Safe f := by
  intro c idx val out
  refine ⟨?_,?_⟩
  · exact ImmutableDataViewGate.denied (slot_at .frozen) rfl rfl
  · exact AsyncMachine.bind.mpr ⟨.error .immutable,cleared f,
      ImmutableDataViewGate.denied (slot_at .frozen) rfl rfl,AsyncMachine.relation.mpr .done⟩

theorem public_error {f : Format} (ok : Safe f) (c : Conversions Memory) (out : After) :
    blocked f c = (.error .immutable,cleared f) ∧
    Gate.run out (blocked f c) = (.error .typeError,cleared f) := by
  have h := ok c (hook c.index) (hook (c.value f.big)) (fun a => hook (out a))
  exact ⟨Gate.enter_iff.mpr (ImmutableDataViewGate.exact_iff.mp h.1),completed.mp h.2⟩

theorem control (f : Format) : Writable f ∧
    Ends (check (slots true) (fun _ => locked true) Site.control.receiver ⟨true,f⟩
      (companionInput f)) (cleared f) (.ok (allowed f)) (afterValue f) :=
  ⟨contrast f,ImmutableDataViewGate.exact_iff.mpr (contrast f).converted⟩

end JsProof.JSCert.Registered.ImmutableDataViewWrite
