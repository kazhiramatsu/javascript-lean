import ObjectModel
import ObjectResizableBuffer

/-!
ECMA-262 (2025) §§25.1.6, 25.2.5. Observable ArrayBuffer and SharedArrayBuffer slots.
This projection has no byte-writing operations. Allocation takes already converted natural
lengths and assumes sufficient host memory. A detached block retains its maximum slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Buffers
open JsProof.Values

/-- Only a live, unshared block can reach the harness detach operation.
For a shared growable block, n is the seq-cst observed byte length. -/
inductive Slots where
  | array (n : Nat) (limit : Option Nat)
  | detached (limit : Option Nat)
  | shared (n : Nat) (limit : Option Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def Slots.isShared : Slots → Bool
  | .shared .. => true
  | _ => false

def Slots.limit : Slots → Option Nat
  | .array _ m | .detached m | .shared _ m => m

def Slots.ceiling (b : Slots) : Nat :=
  match b with
  | .array n m | .shared n m => m.getD n
  | .detached _ => 0

def Slots.size : Slots → Nat
  | .array n _ | .shared n _ => n
  | .detached _ => 0

def Slots.Valid (b : Slots) : Prop :=
  b.size ≤ b.ceiling ∧ b.limit.getD b.size < 2^53

def Slots.create (shared : Bool) (n : Nat) (m : Option Nat) : Option Slots :=
  if n ≤ m.getD n ∧ m.getD n < 2^53 then
    some (if shared then .shared n m else .array n m)
  else none

def Slots.detach : Slots → Option Slots
  | .array _ m => some (.detached m)
  | _ => none

def Slots.project (b : Resizable.Block) : Slots := .array b.size (some b.maximum)

inductive Accessor where
  | byteLength (shared : Bool)
  | maxByteLength (shared : Bool)
  | resizable
  | growable
  | detached
  deriving Repr, DecidableEq, Lean.ToExpr

def Accessor.shared : Accessor → Bool
  | .byteLength s | .maxByteLength s => s
  | .growable => true
  | .resizable | .detached => false

def Accessor.name : Accessor → String
  | .byteLength _ => "byteLength"
  | .maxByteLength _ => "maxByteLength"
  | .resizable => "resizable"
  | .growable => "growable"
  | .detached => "detached"

/-- No prototype test can replace this internal slot check. -/
def matchesBrand (k : Accessor) : Option Slots → Bool
  | none => false
  | some b => b.isShared == k.shared

def sizeValue (n : Nat) := Value.primitive (.number (.ofNat n))
def flagValue (p : Bool) := Value.primitive (.flag p)

def response (k : Accessor) (b : Slots) : Value :=
  match k with
  | .byteLength _ => sizeValue b.size
  | .maxByteLength _ => sizeValue b.ceiling
  | .resizable | .growable => flagValue b.limit.isSome
  | .detached => flagValue (match b with | .detached _ => true | _ => false)

def inspect (k : Accessor) (b : Option Slots) : Completion Value :=
  match b with
  | none => .typeError
  | some s => if s.isShared = k.shared then .normal (response k s) else .typeError

theorem rejected {k : Accessor} {b : Option Slots} :
    inspect k b = .typeError ↔ matchesBrand k b = false := by
  cases b with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some s =>
    rw [inspect, matchesBrand]
    cases s.isShared <;> cases k.shared
    · constructor <;> intro h <;> cases h
    · exact ⟨fun _ => rfl,fun _ => rfl⟩
    · exact ⟨fun _ => rfl,fun _ => rfl⟩
    · constructor <;> intro h <;> cases h

theorem accepted {k : Accessor} {b : Option Slots} {v : Value} :
    inspect k b = .normal v ↔ ∃ s, b = some s ∧ s.isShared = k.shared ∧ response k s = v := by
  constructor
  · intro hit
    cases b with
    | none => cases hit
    | some s =>
      rw [inspect] at hit
      split at hit
      · exact ⟨s, rfl, by assumption, Completion.normal.inj hit⟩
      · cases hit
  · rintro ⟨s, rfl, same, rfl⟩
    simp only [inspect, same, ite_true]

theorem created {shared : Bool} {n : Nat} {m : Option Nat} {b : Slots}
    (h : Slots.create shared n m = some b) :
    b.Valid ∧ b.size = n ∧ b.limit = m ∧ b.isShared = shared ∧
    b.ceiling = m.getD n ∧ b.detach = (if shared then none else some (.detached m)) := by
  rw [Slots.create] at h
  split at h
  · rename_i size
    cases shared <;> cases h <;> exact ⟨size,rfl,rfl,rfl,rfl,rfl⟩
  · cases h

theorem detached_iff {b t : Slots} :
    b.detach = some t ↔ ∃ n m, b = .array n m ∧ t = .detached m := by
  constructor
  · intro h
    cases b with
    | array n m => cases h; exact ⟨n,m,rfl,rfl⟩
    | _ => cases h
  · rintro ⟨n,m,rfl,rfl⟩; rfl

theorem after_detach {b t : Slots} (h : b.detach = some t) :
    t.limit = b.limit ∧ t.size = 0 ∧ t.ceiling = 0 ∧
    inspect .detached (some b) = .normal (flagValue false) ∧
    inspect .detached (some t) = .normal (flagValue true) ∧
    inspect .resizable (some t) = inspect .resizable (some b) ∧
    inspect (.byteLength false) (some t) = .normal (sizeValue 0) ∧
    inspect (.maxByteLength false) (some t) = .normal (sizeValue 0) := by
  obtain ⟨n,m,rfl,rfl⟩ := detached_iff.mp h
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem resized (id : ObjectId) (b : Resizable.Block) (n : Nat) :
    let t := Slots.project (Resizable.resized id b n)
    inspect (.byteLength false) (some t) = .normal (sizeValue n) ∧
    inspect (.maxByteLength false) (some t) = .normal (sizeValue b.maximum) ∧
    inspect .resizable (some t) = .normal (flagValue true) :=
  ⟨rfl,rfl,rfl⟩

end JsProof.Objects.Buffers
