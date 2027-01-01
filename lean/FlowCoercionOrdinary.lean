import FlowCoercionAttempt

/-!
The heap returned even by an unsuccessful first attempt is the input
of the second. Neither an abrupt first call nor an immediate primitive
success carries a second-read premise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.SourceConversion
open Objects (Outcome)
open Objects.Conversion (Operations Hint Attempts Ordinary candidate)
open Objects.Conversion.Exotic (absent argument)
open Proxy (Agrees lift)
variable {sys : Machine} {s t : World} {op : Operations Slots} {m : Module}
  {i : Nat} {k : Key} {r : Reply} {x : Val} {hint : Hint} {pref : Option Hint}

def OrdinaryReady (sys : Machine) (m : Module) (op : Operations Slots) (s : World)
    (i : Nat) (hint : Hint) : Prop :=
  AttemptReady sys m op s i hint.first ∧
  ∀ h, Objects.Conversion.attempt op s.heap i hint.first = some (.normal none,h) →
    AttemptReady sys m op {s with heap := h} i hint.second

def retry (op : Operations Slots) (i : Nat) (hint : Hint) :
    Option Val → Heap → Option (Outcome Slots Val)
  | none,h => (Objects.Conversion.attempt op h i hint.second).map Objects.Conversion.finish
  | some v,h => some (.normal v,h)

theorem ordinary_eq (op : Operations Slots) (h : Heap) (i : Nat) (hint : Hint) :
    Objects.Conversion.ordinary op h i hint =
      (Objects.Conversion.attempt op h i hint.first).bind
        (fun out => out.bind (retry op i hint)) := by
  unfold Objects.Conversion.ordinary
  cases Objects.Conversion.attempt op h i hint.first with
  | none => rfl
  | some pair =>
    obtain ⟨c,_⟩ := pair
    cases c with
    | normal candidate => cases candidate <;> rfl
    | _ => rfl

theorem ordinary_agrees (ready : OrdinaryReady sys m op s i hint) :
    Agrees sys (ordinary m i hint) s (Objects.Conversion.ordinary op s.heap i hint) := by
  rw [ordinary,ordinary_eq]
  apply Agrees.chain (attempt_agrees ready.1)
  intro v h tried
  cases v with
  | some => exact Runs.done
  | none =>
    apply (attempt_agrees (ready.2 h tried)).transform
    · intro v _
      cases v <;> exact Runs.done
    · intro _; rfl
    · intro _ _; rfl

theorem ordinary_iff (ready : OrdinaryReady sys m op s i hint) :
    Runs sys (ordinary m i hint) s r t ↔
      ∃ c h, Ordinary op s.heap i hint (c,h) ∧ r = lift c ∧ t = {s with heap := h} := by
  rw [(ordinary_agrees ready).iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Objects.Conversion.ordinary_iff Iff.rfl

end JsProof.Flow.SourceConversion
