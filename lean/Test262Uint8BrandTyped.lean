import Test262Uint8Guard
import Test262BufferViewTyped

/-!
Apply the Uint8Array brand gate to the projected constructor result for each selected typed array and factory. The slot test does not inspect any option or perform a buffer witness check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Brand
open JsProof.Values JsProof.Objects JsProof.Objects.TypedArrays
open TypedArrayFamily TypedArraySetup TypedArrayStates TypedArrayInstances
open Uint8Guard (Hook Method State prepare optionArg fresh wrong_brand brand)

inductive Format where
  | hex | base64
  deriving DecidableEq, Repr, Lean.ToExpr

def Format.method : Format → Method
  | .hex => .toHex
  | .base64 => .toBase64

def Format.options : Format → Hook
  | .hex => .absent
  | .base64 => .poison

def Format.selection : Format → BufferView.Mode
  | .hex => .direct
  | .base64 => .constructorValue

theorem Format.needs (m : Format) : m.method.factory = false := by cases m <;> rfl

structure Program where
  format : Format
  count : Nat
  skip : Element
  deriving DecidableEq, Repr, Lean.ToExpr

def Program.request (p : Program) := Request.via p.count
def Program.size (p : Program) (e : Element) := p.request.capacity e
def Program.layout (p : Program) (e : Element) (f : Factory) := p.request.layout e f
def Program.launch (p : Program) (e : Element) (f : Factory) :=
  (p.layout e f).store (.live (p.size e))

/-- Give the view a local object number in the realm containing the optional trap.
The backing buffer number is retained. Both read and validation commute with this change. -/
def Program.env (p : Program) (e : Element) (f : Factory) : Uint8Guard.Realm State :=
  {Uint8Guard.realm (p.size e) p.format.options with
   slots := fun id => if id = 1 then (p.launch e f).slots targetId else none
   observe := fun _ => (p.launch e f).load}

variable (p : Program) (e : Element) (f : Factory)

theorem receiver_read : read (p.env e f).slots Uint8Guard.target =
    some (1,(p.layout e f).view) := rfl

theorem receiver_validate (ok : Built p.request e f) :
    validate (p.env e f).slots ((p.env e f).observe h) Uint8Guard.target =
      .normal ⟨1,(p.layout e f).view,.live (p.size e)⟩ := by
  have result := ok.validated
  let w := (p.layout e f).record (.live (p.size e))
  change (if w.outOfBounds then Objects.Completion.typeError else .normal w) = .normal w at result
  change (if w.outOfBounds then Objects.Completion.typeError else .normal _) = _
  split at result
  next => cases result
  next good => rw [ite_eq_right good]; rfl

theorem receiver_brand :
    brand (p.env e f).slots Uint8Guard.target = decide (e = .uint8) := rfl

/-- One fresh trap snapshot suffices for the counterfactual getter. No call to
this getter may be hidden behind a TypeError. -/
def Program.stops (p : Program) (e : Element) (f : Factory) (x : Objects.Value) :=
  let r := p.env e f
  let h := fresh (p.size e) p.format.options
  brand r.slots x = false ∧
  prepare r p.format.method x .undef (optionArg p.format.options) h =
    some (.typeError,h)

theorem stops_iff (x : Objects.Value) :
    p.stops e f x ↔ brand (p.env e f).slots x = false :=
  ⟨And.left, fun bad => ⟨bad,wrong_brand _ _ _ _ _ _ p.format.needs bad⟩⟩

theorem incompatible_iff :
    p.stops e f Uint8Guard.target ↔ e ≠ .uint8 := by
  rw [stops_iff,receiver_brand,decide_eq_false_iff_not]

theorem ordinary_array : p.stops e f (.object 3) := (stops_iff ..).mpr rfl
theorem unbound : p.stops e f .undef := (stops_iff ..).mpr rfl

end JsProof.Test262.Uint8Brand
