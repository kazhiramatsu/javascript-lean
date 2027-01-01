import FlowProxyMatch
import FlowCoercion

/-!
Lift one ordinary conversion attempt. Agreement concerns only the
read and call actually chosen, including a method selected by a getter.
No correspondence is required for a skipped call.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.Proxy
open Objects (Outcome)
variable {sys : Machine} {s : World} {A B : Type} {p : Action A} {q : Option (Outcome Slots A)}
  {k : A → Action B} {f : Outcome Slots A → Outcome Slots B}

theorem Agrees.transform (step : Agrees sys p s q)
    (normal : ∀ x h, Agrees sys (k x) {s with heap := h} (some (f (.normal x,h))))
    (bad : ∀ h, f (.typeError,h) = (.typeError,h))
    (abrupt : ∀ e h, f (.throwValue e,h) = (.throwValue e,h)) :
    Agrees sys (Act.bind p k) s (q.map f) := by
  cases q with
  | none =>
    intro r t ran
    obtain ⟨a,h,left,_⟩ := Runs.bind_iff.mp ran
    exact step _ _ left
  | some pair =>
    obtain ⟨c,h⟩ := pair
    change Runs sys p s (lift c) {s with heap := h} at step
    rw [Option.map_some]
    cases c with
    | typeError => rw [bad]; exact step.aborted
    | throwValue e => rw [abrupt]; exact step.aborted
    | normal v =>
      have ok := normal v h
      cases eq : f (.normal v,h) with
      | mk result u =>
        rw [eq] at ok
        exact step.thenDo ok

theorem Agrees.mapValue (step : Agrees sys p s q) (g : A → B) :
    Agrees sys (Act.bind p fun v => Act.pure (g v)) s (q.map (Outcome.map g)) :=
  step.transform (fun _ _ => Runs.done) (fun _ => rfl) (fun _ _ => rfl)

end JsProof.Flow.Proxy

namespace JsProof.Flow.SourceConversion
open Objects (Outcome)
open Objects.Conversion (Operations Hint Attempts Ordinary candidate)
open Objects.Conversion.Exotic (absent argument)
open Proxy (Agrees lift)
variable {sys : Machine} {s t : World} {op : Operations Slots} {m : Module}
  {i : Nat} {k : Key} {r : Reply} {x : Val} {hint : Hint} {pref : Option Hint}

def CallReady (sys : Machine) (m : Module) (op : Operations Slots) (s : World)
    (i : Nat) (method : Val) (args : List Val) : Prop :=
  callable m s.heap method = op.callable s.heap method ∧
  (op.callable s.heap method = true →
    Agrees sys (Act.invoke method (.object i) args) s
      (op.call s.heap method (.object i) args))

def AttemptReady (sys : Machine) (m : Module) (op : Operations Slots) (s : World)
    (i : Nat) (k : Key) : Prop :=
  Agrees sys (Act.readAt m i k) s (op.get s.heap i k) ∧
  ∀ v h, op.get s.heap i k = some (.normal v,h) →
    CallReady sys m op {s with heap := h} i v []

theorem attempt_agrees (ready : AttemptReady sys m op s i k) :
    Agrees sys (attempt m i k) s (Objects.Conversion.attempt op s.heap i k) := by
  unfold attempt Objects.Conversion.attempt
  apply Agrees.chain ready.1
  intro v h got
  apply Agrees.read
  obtain ⟨same,call⟩ := ready.2 v h got
  dsimp only at same call ⊢
  rw [same]
  cases yes : op.callable h v with
  | false => exact Runs.done
  | true => exact (call yes).mapValue candidate

theorem attempt_iff {out : Exit (Option Val)} (ready : AttemptReady sys m op s i k) :
    Runs sys (attempt m i k) s out t ↔
      ∃ c h, Attempts op s.heap i k (c,h) ∧ out = lift c ∧ t = {s with heap := h} := by
  rw [(attempt_agrees ready).iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Objects.Conversion.attempt_iff Iff.rfl

end JsProof.Flow.SourceConversion
