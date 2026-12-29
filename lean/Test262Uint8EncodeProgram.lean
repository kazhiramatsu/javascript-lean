import Test262Uint8EncodeOutput

/-!
Keep the post-option result, option calls, and contents observation together. A successful mutation case supplies a physical single-byte write at the receiver offset, with the same value used by the encoder.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Encode
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text
open Uint8Guard (Method Config Hook key)

open Uint8Store (Copied Target)
open BufferSlots.Read (ascii)

def literal (data : List Nat) (opts : Options) (answer : Option Text) : Probe :=
  ⟨data,opts,answer,data,[]⟩

structure Effects where
  count : Nat
  wrapped : Text
  stringCalls : Nat
  source : List Nat
  firstAlphabet : Text
  result : Text
  reads : Nat
  initial : Nat
  changed : Nat
  secondAlphabet : Text
  finalText : Text
  inspected : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def opt (alphabet : Field) : Options := some {alphabet}

def Effects.last (p : Effects) : Probe :=
  ⟨[p.initial],opt (.getter p.secondAlphabet (some p.changed)),some p.finalText,[p.inspected],[2]⟩

def Effects.probes (p : Effects) :=
  let xs := List.replicate p.count 0
  [literal xs (opt (.wrapper p.wrapped)) none, literal xs (opt .poison) none,
   ⟨p.source,opt (.getter p.firstAlphabet none),some p.result,p.source,[2]⟩,p.last]

inductive Program where
  | plain (qs : List Probe)
  | effects (p : Effects)
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.probes : Program → List Probe
  | .plain qs => qs
  | .effects p => p.probes

def Guarded : Program → Prop
  | .plain xs => xs ≠ []
  | .effects p => p.count ≤ 4096 ∧ p.stringCalls = 0 ∧ p.reads = 1 ∧ p.initial < 256 ∧
    p.changed < 256 ∧ p.changed = p.inspected

def guarded : Program → Bool
  | .plain xs => !xs.isEmpty
  | .effects p => decide (p.count ≤ 4096 ∧ p.stringCalls = 0 ∧ p.reads = 1 ∧ p.initial < 256 ∧
    p.changed < 256 ∧ p.changed = p.inspected)

theorem guarded_iff : guarded p = true ↔ Guarded p := by
  cases p with
  | plain xs => cases xs <;> simp [guarded,Guarded]
  | effects => exact decide_eq_true_iff

inductive Executed : List Probe → Prop where
  | nil : Executed []
  | next : Recorded p → Executed rest → Executed (p::rest)

theorem executed_iff : xs.all Probe.passes = true ↔ Executed xs := by
  induction xs with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,recorded_iff,ih]
    exact ⟨fun ok => .next ok.1 ok.2,fun ok => by cases ok with | next x xs => exact ⟨x,xs⟩⟩

theorem Executed.each (ok : Executed xs) (mem : p ∈ xs) : Recorded p := by
  induction ok with
  | nil => cases mem
  | next step _ ih =>
    cases mem with
    | head => exact step
    | tail _ rest => exact ih rest

def Runs (p : Program) := Guarded p ∧ Executed p.probes
def approved (p : Program) := guarded p && p.probes.all Probe.passes

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,Runs,Bool.and_eq_true,guarded_iff,executed_iff]

theorem Runs.mutation (ok : Runs (.effects p)) (id : Nat) :
    p.inspected = p.changed ∧
    (∃ h t, Copied (.full [p.initial]) ⟨0,[p.inspected],false⟩ id h t) ∧
    ∃ (c : Config) (h : Heap Memory),
      Entry .toBase64 p.last.options [p.initial] .undef
        (.normal ⟨c,some (witness [p.inspected])⟩,h) ∧
      h.extra = Memory.mk [p.inspected] [2] ∧
      Base64.Encodes (url c) c.omitPadding [p.inspected] p.finalText := by
  have observed : Recorded p.last :=
    ok.2.each (.tail _ (.tail _ (.tail _ (.head _))))
  refine ⟨ok.1.2.2.2.2.2.symm,Uint8Store.copy (n := 0) observed.1 ?_ id,observed.encoded rfl⟩
  exact ⟨Nat.le_refl 0,Nat.le_refl 1,valid_bytes observed.2.1⟩

end JsProof.Test262.Uint8Encode
