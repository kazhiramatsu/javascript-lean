import Test262Uint8EncodeField

/-!
Source-bound answers and post-getter bytes, including the distinction between an incompatible option and an unexpected user exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Encode
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text
open Uint8Guard (Method Config Hook key)

open Uint8Store (Viewed Ready Target)
open Base64 (Encodes encode encode_iff)

def valid (xs : List Nat) := decide (xs.length < 2^53) && xs.all (fun x => decide (x < 256))

theorem valid_iff :
    valid xs = true ↔ Ready (.full xs) := by
  rw [valid, Bool.and_eq_true,decide_eq_true_eq,octets_iff,Ready,Target.bytes,Target.full]
  simp only [List.nil_append,List.append_nil]

theorem valid_bytes (ok : Ready (.full xs)) : Octets xs := by
  have h := valid_iff.mpr ok
  rw [valid,Bool.and_eq_true,octets_iff] at h
  exact h.2

def url (c : Config) := decide (c.alphabet = .url)

structure Probe where
  before : List Nat
  options : Options
  answer : Option Text
  after : List Nat
  log : List Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def witness (xs : List Nat) : TypedArrays.Witness :=
  ⟨1,⟨.uint8,8,0,some xs.length⟩,.live xs.length⟩

/-- A TypeError is distinct from an arbitrary user throw. The normal branch
must have observed the current fixed-length array, not a stale buffer. -/
inductive Output (xs : List Nat) :
    Objects.Completion Uint8Guard.Ready → Option Text → Prop where
  | failed : Output xs .typeError none
  | success : Encodes (url c) c.omitPadding xs s →
      Output xs (.normal ⟨c,some (witness xs)⟩) (some s)

def matchesOutput (xs : List Nat) :
    Objects.Completion Uint8Guard.Ready → Option Text → Bool
  | .typeError,none => true
  | .normal ⟨c,v⟩, some s => decide (v = some (witness xs)) &&
      decide (encode (url c) c.omitPadding xs = s)
  | _,_ => false

theorem matches_iff (valid : Octets xs) :
    matchesOutput xs out answer = true ↔ Output xs out answer := by
  constructor
  · intro ok
    cases out with
    | typeError => cases answer with
      | some => cases ok
      | none => exact .failed
    | throwValue => cases answer <;> cases ok
    | normal r =>
      obtain ⟨c,v⟩ := r
      cases answer with
      | none => cases ok
      | some s =>
        rw [matchesOutput,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
        obtain ⟨rfl,eq⟩ := ok
        exact .success ((encode_iff valid).mp eq)
  · intro ok
    cases ok with
    | failed => rfl
    | success seen =>
      rw [matchesOutput,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
      exact ⟨rfl,seen.exact⟩

def Probe.passes (p : Probe) :=
  valid p.before && valid p.after &&
  match enter .toBase64 p.options p.before .undef with
  | none => false
  | some (o,h) => decide (h.extra = Memory.mk p.after p.log) && matchesOutput p.after o p.answer

def Recorded (p : Probe) :=
  Ready (.full p.before) ∧ Ready (.full p.after) ∧
  ∃ o h, Entry .toBase64 p.options p.before .undef (o,h) ∧
    h.extra = Memory.mk p.after p.log ∧ Output p.after o p.answer

theorem recorded_iff : p.passes = true ↔ Recorded p := by
  rw [Probe.passes,Recorded,Bool.and_eq_true,Bool.and_eq_true,valid_iff,valid_iff]
  constructor
  · rintro ⟨⟨pre,post⟩,run⟩
    split at run
    · cases run
    next o h done =>
      rw [Bool.and_eq_true,decide_eq_true_eq,matches_iff (valid_bytes post)] at run
      exact ⟨pre,post,o,h,enter_iff.mp done,run⟩
  · rintro ⟨pre,post,o,h,done,memory,result⟩
    rw [enter_iff.mpr done]
    exact ⟨⟨pre,post⟩,by
      rw [Bool.and_eq_true,decide_eq_true_eq,matches_iff (valid_bytes post)]
      exact ⟨memory,result⟩⟩

theorem Recorded.source (ok : Recorded p) :
    Viewed (.full p.before) ∧ Viewed (.full p.after) := ⟨ok.1.viewed,ok.2.1.viewed⟩

theorem Recorded.encoded (ok : Recorded p) (success : p.answer = some s) :
    ∃ (c : Config) (h : Heap Memory), Entry .toBase64 p.options p.before .undef
      (.normal ⟨c,some (witness p.after)⟩,h) ∧ h.extra = Memory.mk p.after p.log ∧
      Encodes (url c) c.omitPadding p.after s := by
  obtain ⟨_,_,o,h,done,state,emit⟩ := ok
  rw [success] at emit
  cases emit with
  | success seen => exact ⟨_,h,done,state,seen⟩

end JsProof.Test262.Uint8Encode
