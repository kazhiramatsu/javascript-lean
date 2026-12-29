import ObjectBufferSlots
import ObjectImmutableBuffer

/-!
Immutable ArrayBuffers, Stage 2.7 draft of 2026-11-13, §§25.1.3.3–5, 25.1.6.1, 25.1.6.8–9.
Methods dispatch on internal slots before any argument conversion. Only the slice
method performs an initial detached check before evaluating the bounds.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Buffers.Lock
open JsProof.Values

structure Buffer where
  slots : Slots
  immutable : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def Buffer.valid (b : Buffer) : Prop :=
  b.slots.Valid ∧ (b.immutable = true → ∃ n, b.slots = .array n none)

def ofBlock (b : ImmutableBuffer.Block) : Buffer := ⟨.array b.data.length none,b.immutable⟩

theorem physical_valid (b : ImmutableBuffer.Block) (size : b.data.length < 2^53) :
    (ofBlock b).valid :=
  ⟨⟨Nat.le_refl _,size⟩,fun _ => ⟨_,rfl⟩⟩

inductive Method where
  | getter | slice | transfer
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.name : Method → String
  | .getter => "immutable"
  | .slice => "sliceToImmutable"
  | .transfer => "transferToImmutable"

def Method.title : Method → String
  | .getter => "get immutable"
  | m => m.name

def Method.arity : Method → Nat
  | .slice => 2
  | _ => 0

inductive Refusal where
  | slot | shared | detached
  deriving Repr, DecidableEq

inductive Start where
  | denied (why : Refusal)
  | observed (locked : Bool)
  | bounds (size : Nat)
  | length (receiver : Buffer)
  deriving Repr, DecidableEq

def enter (m : Method) : Option Buffer → Start
  | none => .denied .slot
  | some b =>
    if b.slots.isShared then .denied .shared
    else match m with
      | .getter => .observed b.immutable
      | .slice =>
        match b.slots with
        | .detached .. => .denied .detached
        | _ => .bounds b.slots.size
      | .transfer => .length b

inductive Entered (m : Method) : Option Buffer → Start → Prop where
  | absent : Entered m none (.denied .slot)
  | shared : Entered m (some ⟨.shared n bound,flag⟩) (.denied .shared)
  | observed : m = .getter → b.slots.isShared = false →
      Entered m (some b) (.observed b.immutable)
  | detached : m = .slice → Entered m (some ⟨.detached bound,flag⟩) (.denied .detached)
  | bounds : m = .slice → Entered m (some ⟨.array n bound,flag⟩) (.bounds n)
  | length : m = .transfer → b.slots.isShared = false →
      Entered m (some b) (.length b)

theorem enter_iff : enter m b = s ↔ Entered m b s := by
  constructor
  · rintro rfl
    cases b with
    | none => exact .absent
    | some b =>
      obtain ⟨slot,flag⟩ := b
      cases slot with
      | shared => exact .shared
      | detached =>
        cases m with
        | getter => exact .observed rfl rfl
        | slice => exact .detached rfl
        | transfer => exact .length rfl rfl
      | array =>
        cases m with
        | getter => exact .observed rfl rfl
        | slice => exact .bounds rfl
        | transfer => exact .length rfl rfl
  · intro ok
    cases ok with
    | absent | shared => rfl
    | observed eq no => rw [eq,enter,no]; rfl
    | length eq no => rw [eq,enter,no]; rfl
    | detached eq | bounds eq => cases eq; rfl

theorem matches_brand (b : Option Buffer) :
    matchesBrand (.byteLength false) (b.map Buffer.slots) = false ↔
    ∀ m, enter m b = .denied .slot ∨ enter m b = .denied .shared := by
  cases b with
  | none => exact ⟨fun _ _ => .inl rfl,fun _ => rfl⟩
  | some b =>
    obtain ⟨s,flag⟩ := b
    cases s with
    | shared => exact ⟨fun _ _ => .inr rfl,fun _ => rfl⟩
    | array | detached =>
      constructor
      · intro no; cases no
      · intro no; cases no .getter with
        | inl bad | inr bad => cases bad

structure Coercions (S : Type) where
  bounds : Nat → S → Completion Value × S
  length : Buffer → S → Completion Value × S

def invoke (callbacks : Coercions S) (method : Method) (b : Option Buffer) (s : S) :
    Completion Value × S :=
  match enter method b with
  | .denied _ => (.typeError,s)
  | .observed flag => (.normal (flagValue flag),s)
  | .bounds n => callbacks.bounds n s
  | .length x => callbacks.length x s

theorem before_conversion (callbacks : Coercions S) (m : Method) (s : S)
    (bad : matchesBrand (.byteLength false) (b.map Buffer.slots) = false) :
    invoke callbacks m b s = (.typeError,s) := by
  unfold invoke
  cases (matches_brand b).mp bad m with
  | inl no | inr no => rw [no]

theorem immutable_read (callbacks : Coercions S) (s : S) (b : ImmutableBuffer.Block) :
    invoke callbacks .getter (some (ofBlock b)) s = (.normal (flagValue b.immutable),s) := rfl

theorem detached_order (callbacks : Coercions S) (s : S) (max : Option Nat) :
    invoke callbacks .slice (some ⟨.detached max,false⟩) s = (.typeError,s) ∧
    invoke callbacks .transfer (some ⟨.detached max,false⟩) s =
      callbacks.length ⟨.detached max,false⟩ s ∧
    invoke callbacks .getter (some ⟨.detached max,false⟩) s = (.normal (flagValue false),s) :=
  ⟨rfl,rfl,rfl⟩

end JsProof.Objects.Buffers.Lock
