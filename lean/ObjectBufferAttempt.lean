import ObjectBufferAttemptArg

/-!
ECMA-262 2025 ArrayBufferCopyAndDetach, resize and grow through the input checks.
The built-in host hooks return unhandled. A growing shared block has no concurrent writer.
A ready result only admits a later allocation or update, never asserts its success.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Buffers.Attempt
open JsProof.Values

inductive Operation where
  | resize | grow | move (method : Move.Method)
  deriving Repr, DecidableEq, Lean.ToExpr

def Operation.name : Operation → String
  | .resize => "resize"
  | .grow => "grow"
  | .move m => m.name

def Operation.shared : Operation → Bool
  | .grow => true
  | _ => false

def Operation.needsLimit : Operation → Bool
  | .resize | .grow => true
  | .move _ => false

def Operation.keepsLimit : Operation → Bool
  | .move .fixed => false
  | _ => true

inductive Status where
  | typeError | rangeError | admitted (bytes : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Phase where
  | slot | shared | conversion | index | detached | limit | shrink | ready (bytes : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def Phase.status : Phase → Status
  | .slot | .shared | .conversion | .detached => .typeError
  | .index | .limit | .shrink => .rangeError
  | .ready n => .admitted n

structure Report where
  phase : Phase
  slots : Option Slots
  trace : List Event
  deriving Repr, DecidableEq, Lean.ToExpr

def Operation.gate (op : Operation) (b : Slots) : Option Phase :=
  if op.needsLimit && b.limit.isNone then some .slot
  else if b.isShared = op.shared then none else some .shared

def decideSize (op : Operation) (b : Slots) (n : Nat) : Phase :=
  match b with
  | .detached _ => .detached
  | _ =>
    if op.keepsLimit && b.limit.any (fun m => decide (m < n)) then .limit
    else if op.shared && decide (n < b.size) then .shrink
    else .ready n

def post (op : Operation) (x : Number) (b : Slots) : Phase :=
  match DataViews.toIndex x with
  | .error _ => .index
  | .ok n => decideSize op b n

def finish (op : Operation) (b : Slots) (a : Argument) : Option Report :=
  match op,a with
  | .move _,.missing => some ⟨decideSize op b b.size,some b,[]⟩
  | _,_ => do
    let (result,h) ← convert b a
    let phase ← match result with
      | .typeError => some Phase.conversion
      | .normal n => some (post op n h.extra.buffer)
      | .throwValue _ => none
    return ⟨phase,some h.extra.buffer,h.extra.log⟩

def attempt (op : Operation) (b : Option Slots) (a : Argument) : Option Report :=
  match b with
  | none => some ⟨.slot,none,[]⟩
  | some key =>
    match op.gate key with
    | some reason => some ⟨reason,b,[]⟩
    | none => finish op key a

inductive Attempted (op : Operation) (a : Argument) : Option Slots → Report → Prop
  | absent : Attempted op a none ⟨.slot,none,[]⟩
  | refused : op.gate b = some reason → Attempted op a (some b) ⟨reason,some b,[]⟩
  | passed : op.gate b = none → finish op b a = some r → Attempted op a (some b) r

theorem attempted_iff {op b a r} : attempt op b a = some r ↔ Attempted op a b r := by
  constructor
  · cases b with
    | none => intro h; cases h; exact .absent
    | some s =>
      rw [attempt]
      cases g : op.gate s with
      | none => exact fun yes => .passed g yes
      | some why => intro h; cases h; exact .refused g
  · intro hit
    cases hit with
    | absent => rfl
    | refused gate => rw [attempt,gate]
    | passed gate done => rw [attempt,gate]; exact done

theorem no_conversion {op b phase} (bad : Operation.gate op b = some phase) (a : Argument) :
    attempt op (some b) a = some ⟨phase,some b,[]⟩ ∧ phase.status = .typeError := by
  refine ⟨attempted_iff.mpr (.refused bad),?_⟩
  rw [Operation.gate] at bad
  split at bad
  · cases bad; rfl
  split at bad
  · cases bad
  · cases bad; rfl

theorem poison {op b} (yes : Operation.gate op b = none) :
    attempt op (some b) .hostile =
      some ⟨.conversion,some b,[.valueOf,.toString]⟩ := by
  rw [attempt,yes]
  cases op <;> rfl

theorem hooks_preserved (n max : Nat) :
    attempt .resize (some (.array n (some max))) (.hook true) =
      some ⟨.detached,some (.detached (some max)),[.valueOf,.detach,.called]⟩ ∧
    attempt .resize (some (.detached (some max))) (.hook false) =
      some ⟨.detached,some (.detached (some max)),[.valueOf,.called]⟩ :=
  ⟨rfl,rfl⟩

theorem no_maximum (n : Nat) (a : Argument) :
    attempt .resize (some (.array n none)) a = some ⟨.slot,some (.array n none),[]⟩ ∧
    attempt .grow (some (.shared n none)) a = some ⟨.slot,some (.shared n none),[]⟩ :=
  ⟨rfl,rfl⟩

theorem too_large (op : Operation) (b : Slots) (yes : op.gate b = none) :
    attempt op (some b) (.number (Int.ofNat (2^53))) = some ⟨.index,some b,[]⟩ := by
  rw [attempt,yes]
  cases op <;> rfl

theorem below_zero (op : Operation) (b : Slots) (yes : op.gate b = none) :
    attempt op (some b) (.number (-1)) = some ⟨.index,some b,[]⟩ := by
  rw [attempt,yes]
  cases op <;> rfl

end JsProof.Objects.Buffers.Attempt
