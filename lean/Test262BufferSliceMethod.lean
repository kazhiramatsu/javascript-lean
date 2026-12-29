import ObjectBufferSliceArgs
import Test262BufferSpecies
import Test262GeneratorMetaRealm

/-!
The built-in function in its pristine holder has arity two and is extensible.
Borrowed calls use the actual receiver slots. A missing slot and the opposite brand
both fail before either numeric conversion or a constructor call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferSlice
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Objects.Buffers.Slice


def methodId (s : Bool) := if s then 7 else 6
def holder (s : Bool) := if s then 5 else 4
def sliceKey := Key.string (BufferSlots.Read.ascii "slice")

def intrinsic : Heap Unit :=
  let prototype := fun s => ({properties :=
    [(sliceKey,.data (.object (methodId s)) true false true)]} : Object)
  let fn := GeneratorMeta.fn GeneratorMeta.functionProto "slice" 2
  ⟨[{}, {}, {}, {}, prototype false, prototype true, fn, fn],()⟩

def deny : Calls Unit := fun _ _ _ h => (.typeError,h)

def lookup (s : Bool) := get deny intrinsic (holder s) sliceKey (.object (holder s)) 2

theorem method_found (s : Bool) :
    Get deny intrinsic (holder s) sliceKey (.object (holder s)) 2
      (.normal (.object (methodId s)),intrinsic) := by
  cases s <;> exact get_iff.mpr rfl

def openMethod (s : Bool) : Bool :=
  match lookup s with
  | some (.normal (.object id),h) => ((h.node id).map Object.extensible).getD false
  | _ => false

theorem extensible (s : Bool) : openMethod s = true := by
  cases s <;> rfl

inductive Receiver where
  | primitive (value : Datum)
  | symbol
  | object | array | buffer (shared : Bool) (n : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def Receiver.slots : Receiver → Option Slots
  | .buffer shared n => some (fixed shared n)
  | _ => none

def borrowed (s : Bool) (r : Receiver) := startGate s r.slots

theorem cross_brand (s : Bool) (n : Nat) :
    borrowed s (.buffer (!s) n) = some .wrongKind := by
  cases s <;> rfl

theorem ordinary_rejected (s : Bool) :
    borrowed s .object = some .absent ∧ borrowed s .array = some .absent :=
  ⟨rfl,rfl⟩

theorem primitive_rejected (s : Bool) (v : Datum) :
    borrowed s (.primitive v) = some .absent := rfl

inductive Expect where
  | distinct
  | length (d : Datum)
  | effects (log : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Trial where
  args : Arguments
  expected : Expect
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Program where
  | property (shared : Bool)
  | throws (shared : Bool) (values : List Receiver)
  | slices (shared : Bool) (length : Nat) (steps : List Trial)
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.shared : Program → Bool
  | .property s | .throws s _ | .slices s .. => s

def Program.count : Program → Nat
  | .property _ => 1
  | .throws _ rs => rs.length
  | .slices _ _ xs => xs.length

def observe (s : Bool) (b : Block) (log : Text) : Expect → Bool
  | .distinct => b.id != 0
  | .length d => match b.slots with
    | some slots => BufferSlots.query (.byteLength s) slots (some d)
    | none => false
  | .effects desired => decide (log = desired)

theorem length_observed {s b log v} (yes : observe s b log (.length v) = true) :
    ∃ k, b.slots = some k ∧ BufferSlots.Observes (.byteLength s) k (some v) := by
  rw [observe] at yes
  cases slots : b.slots with
  | none => rw [slots] at yes;cases yes
  | some k =>
    rw [slots] at yes
    exact ⟨k,rfl,BufferSlots.query_iff.mp yes⟩

theorem log_observed {s b log v} (yes : observe s b log (.effects v) = true) :
    log = v := of_decide_eq_true yes

end JsProof.Test262.BufferSlice
