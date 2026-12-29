import Test262Uint8OptionsReadOption

/-!
The complete script checks two wrapper failures, two user objects with a poisoned coercion, unchanged counters, two accessor calls, and both output images. Each refusal also witnesses the reads leading to the exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Options
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open Uint8Guard (Method Config)
open Uint8Encode (Memory Options)

open Uint8Encode (Field Fields)
open Uint8Decode (Request Called Accepted Checked)

structure Refusal where
  target : Option Target
  input : Text
  boxed : Option Text
  deriving Repr, DecidableEq, Lean.ToExpr

def Refusal.value (b : Refusal) : Field :=
  match b.boxed with | some t => .wrapper t | none => .poison

def Refusal.valid (b : Refusal) := ready (b.target.getD (.full [])) && decide (b.input.length < 2^53)

def Refusal.Outcome (b : Refusal) (k : Slot) : Prop :=
  let q := k.request b.target b.input b.value
  Ready q.window ∧ q.input.length < 2^53 ∧ Checked q (.typeError,q.initial) ∧
    Uint8Guard.Reads q.method q.env.call 1 0 q.initial (.typeError,q.initial)

theorem Refusal.valid_iff (b : Refusal) (k : Slot) : b.valid = true ↔ b.Outcome k := by
  have bad : b.value = .poison ∨ ∃ t, b.value = .wrapper t := by
    rw [value]
    cases b.boxed with | none => exact .inl rfl | some s => exact .inr ⟨s,rfl⟩
  rw [valid,Bool.and_eq_true,ready_iff,decide_eq_true_eq]
  exact ⟨fun ok => ⟨ok.1,ok.2,rejected_object _ _ _ bad,option_read _ _ _ bad⟩,
    fun ok => ⟨ok.1,ok.2.1⟩⟩

structure Allowed where
  target : Option Target
  input : Text
  getterValue : Text
  claim : Claim
  accesses : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def Allowed.probe (a : Allowed) (k : Slot) : Probe Request :=
  ⟨k.success a.target a.input a.getterValue,a.claim⟩

def Allowed.Outcome (a : Allowed) (k : Slot) : Prop :=
  a.accesses = 1 ∧
  ∃ out, Called (a.probe k).input out ∧ Observed a.claim out

def Allowed.valid (a : Allowed) (k : Slot) :=
  decide (a.accesses = 1) && passed Uint8Decode.run [a.probe k]

theorem Allowed.valid_iff (a : Allowed) (k : Slot) : a.valid k = true ↔ a.Outcome k := by
  rw [valid,Bool.and_eq_true,decide_eq_true_eq,passed_iff Uint8Decode.call_iff,Outcome]
  exact ⟨fun ok => ⟨ok.1,ok.2.each (.head _)⟩,fun ⟨count,_,run,seen⟩ =>
    ⟨count,.cons run seen .nil⟩⟩

theorem Allowed.Outcome.effect (ok : Allowed.Outcome a k) :
    let q := (a.probe k).input
    ∃ c h, Checked q (.normal ⟨c,q.view⟩,h) ∧ h.extra = Memory.mk q.data [k.index] := by
  obtain ⟨_,_,done,_⟩ := ok
  exact once k done

structure Program where
  boxedA : Refusal
  boxedB : Refusal
  poisonA : Refusal
  poisonB : Refusal
  seenA : Nat
  seenB : Nat
  alphabet : Allowed
  handling : Allowed
  deriving Repr, DecidableEq, Lean.ToExpr

def approved (p : Program) :=
  p.boxedA.valid && p.boxedB.valid && p.poisonA.valid && p.poisonB.valid &&
  decide (p.seenA = 0 ∧ p.seenB = 0) && p.alphabet.valid .alphabet && p.handling.valid .last

def Runs (p : Program) :=
  p.boxedA.Outcome .alphabet ∧ p.boxedB.Outcome .last ∧
  p.poisonA.Outcome .alphabet ∧ p.poisonB.Outcome .last ∧
  p.seenA = 0 ∧ p.seenB = 0 ∧ p.alphabet.Outcome .alphabet ∧ p.handling.Outcome .last

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  simp only [approved,Runs,Bool.and_eq_true,decide_eq_true_eq,and_assoc,
    Refusal.valid_iff p.boxedA .alphabet,Refusal.valid_iff p.boxedB .last,
    Refusal.valid_iff p.poisonA .alphabet,Refusal.valid_iff p.poisonB .last,Allowed.valid_iff]

end JsProof.Test262.Uint8Options
