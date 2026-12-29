import Test262BufferBoundaryRead

/-!
Both choices of data-block allocation for a valid resize are checked. A caught
allocation failure leaves the old block, skips the disjunction's right operand,
and preserves the unassigned result variable. The independent slice can allocate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferBoundary
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Objects.Buffers.Attempt


open BufferSlots (query Observes query_iff)

def Init.block (b : Init) : Resizable.Block := ⟨b.length,b.max,DataViews.zeros⟩
def Init.slots (b : Init) := Buffers.Slots.project b.block
def Init.ready (b : Init) : Bool := decide (b.length ≤ b.max ∧ b.max < 2^53)

def len (arg : Option Nat) := arg.getD 0
def input : Option Nat → Argument
  | none => .missing
  | some n => .number (.ofNat n)

def admitted (b : Init) (n : Option Nat) : Bool :=
  decide (attempt .resize (some b.slots) (input n) =
    some ⟨.ready (len n),some b.slots,[]⟩)

structure Result where
  caught : Bool
  value : Datum
  current : Buffers.Slots
  lengthRead : Option Nat
  slice : Buffers.Slots
  deriving Repr, DecidableEq, Lean.ToExpr

def result (success : Bool) (x : Resizable.Block) : Result :=
  ⟨!success,.undef,.project x,if success then some x.size else none,.array x.size none⟩

def step (b : Init) (arg : Option Nat) (expected : Nat) (resources : Bool) : Option Result :=
  let (success,x) := Resizable.resize 0 b.block (len arg) resources
  if !success || query (.byteLength false) (.project x) (some (.number (.ofNat expected))) then
    some (result success x)
  else none

inductive Step (b : Init) (arg : Option Nat) (expected : Nat) (resources : Bool) : Result → Prop
  | caught : Resizable.Resize 0 b.block (len arg) resources (false,x) →
      Step b arg expected resources (result false x)
  | normal : Resizable.Resize 0 b.block (len arg) resources (true,x) →
      Observes (.byteLength false) (.project x) (some (.number (.ofNat expected))) →
      Step b arg expected resources (result true x)

theorem step_iff {b n e res r} : step b n e res = some r ↔ Step b n e res r := by
  constructor
  · intro hit
    rw [step] at hit
    cases choice : Resizable.resize 0 b.block (len n) res with
    | mk ok t =>
      rw [choice] at hit
      cases ok
      · cases hit; exact .caught (Resizable.resize_iff.mp choice)
      · dsimp only at hit
        split at hit
        next obs =>
          cases hit
          exact .normal (Resizable.resize_iff.mp choice) (query_iff.mp obs)
        · cases hit
  · intro checked
    cases checked with
    | caught run => rw [step,Resizable.resize_iff.mpr run]; rfl
    | normal run obs =>
      simp only [step,Resizable.resize_iff.mpr run,query_iff.mpr obs,Bool.or_true,ite_true]

theorem Step.summary {b n e res r} (ok : Step b n e res r) :
    r.value = .undef ∧ r.current.limit = some b.max ∧
    r.slice = .array r.current.size none ∧
    (r.caught = true ∧ r.current = b.slots ∧ r.lengthRead = none ∨
     r.caught = false ∧ r.current = .array (len n) (some b.max) ∧
     r.lengthRead = some (len n)) := by
  cases ok with
  | caught a =>
    obtain ⟨rfl,_⟩ := a.refused
    exact ⟨rfl,rfl,rfl,.inl ⟨rfl,rfl,rfl⟩⟩
  | normal a _ =>
    cases a
    exact ⟨rfl,rfl,rfl,.inr ⟨rfl,rfl,rfl⟩⟩

/-- A no-argument slice is permitted on either live result, regardless of
the resource outcome of resize. It creates a separate fixed block. -/
theorem Step.sliceCopy {b n e res r} (ok : Step b n e res r) :
    ∃ success x, Resizable.Resize 0 b.block (len n) res (success,x) ∧
      r.current = Buffers.Slots.project x ∧ r.slice = .array x.size none ∧
      Move.Copy 0 1 x.size x.size x.data (Move.copied 0 1 x.size x.size x.data) := by
  cases ok with
  | caught a => exact ⟨false,_,a,rfl,rfl,Move.copy_bytes (by decide) _ _ _⟩
  | normal a _ => exact ⟨true,_,a,rfl,rfl,Move.copy_bytes (by decide) _ _ _⟩

end JsProof.Test262.BufferBoundary
