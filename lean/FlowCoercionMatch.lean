import FlowCoercionOrdinary

/-!
A complete conversion in either direction. The Test262 correspondence
is parameterized by primitive Get, IsCallable and Call observations.
The nullish method case discards the exotic hint argument, while an
exotic call receives exactly one argument even for the default hint.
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
open Objects.Conversion.Exotic (Converts)
variable {sym : Nat} {method : Val}

def MethodReady (sys : Machine) (m : Module) (op : Operations Slots) (s : World)
    (i : Nat) (pref : Option Hint) (method : Val) : Prop :=
  if absent method then OrdinaryReady sys m op s i (pref.getD .number)
  else CallReady sys m op s i method [argument pref]

def Ready (sys : Machine) (m : Module) (op : Operations Slots) (sym : Nat)
    (s : World) (pref : Option Hint) : Val → Prop
  | .object i =>
    primitiveKey = .symbol sym ∧
    Agrees sys (Act.readAt m i primitiveKey) s (op.get s.heap i (.symbol sym)) ∧
    ∀ v h, op.get s.heap i (.symbol sym) = some (.normal v,h) →
      MethodReady sys m op {s with heap := h} i pref v
  | _ => True

def selected (op : Operations Slots) (i : Nat) (pref : Option Hint)
    (method : Val) (h : Heap) : Option (Outcome Slots Val) :=
  if absent method then Objects.Conversion.ordinary op h i (pref.getD .number)
  else if op.callable h method then
    (op.call h method (.object i) [argument pref]).map Objects.Conversion.Exotic.conclude
  else some (.typeError,h)

theorem exotic_agrees (ready : MethodReady sys m op s i pref method) :
    Agrees sys (exotic m i pref method) s (selected op i pref method s.heap) := by
  unfold MethodReady at ready
  unfold exotic selected
  cases no : absent method with
  | true =>
    rw [ite_eq_left no] at ready
    exact ordinary_agrees ready
  | false =>
    rw [no] at ready
    obtain ⟨same,call⟩ := ready
    apply Agrees.read
    rw [same]
    cases yes : op.callable s.heap method with
    | false => exact Runs.done
    | true =>
      apply (call yes).transform
      · intro v _
        cases v <;> exact Runs.done
      · intro _; rfl
      · intro _ _; rfl

theorem agrees (ready : Ready sys m op sym s pref x) :
    Agrees sys (primitive m pref x) s (Objects.Conversion.Exotic.run op sym s.heap pref x) := by
  cases x with
  | symbol | primitive => exact Runs.done
  | object i =>
    obtain ⟨_,get,next⟩ := ready
    rw [primitive,Objects.Conversion.Exotic.run,Objects.Conversion.Exotic.fromObject]
    refine get.chain (next := selected op i pref) ?_
    intro v h read
    exact exotic_agrees (next v h read)

theorem primitive_iff (ready : Ready sys m op sym s pref x) :
    Runs sys (primitive m pref x) s r t ↔
      ∃ c h, Converts op sym s.heap pref x (c,h) ∧ r = lift c ∧ t = {s with heap := h} := by
  rw [(agrees ready).iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Objects.Conversion.Exotic.run_iff Iff.rfl

theorem returns_primitive {v : Val} (ready : Ready sys m op sym s pref x)
    (normal : Runs sys (primitive m pref x) s (.ok v) t) :
    Objects.Conversion.IsPrimitive v := by
  obtain ⟨c,_,step,result,_⟩ := (primitive_iff ready).mp normal
  cases c with
  | normal => cases result; exact Converts.primitive step
  | _ => cases result

end JsProof.Flow.SourceConversion
