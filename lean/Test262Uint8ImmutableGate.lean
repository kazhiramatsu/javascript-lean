import Test262Uint8Guard
import Test262TypedImmutableGatePrepare

/-!
Immutable ArrayBuffer proposal. The element-kind check precedes the write gate. Failure bypasses every continuation, including GetOptionsObject, both user getters, decoding and SetValueInBuffer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Immutable
open JsProof.Values JsProof.Objects
open TypedArrays.Immutable (World)
open ByteConversions (Column)
open TypedImmutableGate (Prepared Built full slots column usable Converted)
open Uint8Guard (Method)

inductive Kind where
  | base64 | hex
  deriving Repr, DecidableEq, Lean.ToExpr

def Kind.method : Kind → Method
  | .base64 => .setFromBase64
  | .hex => .setFromHex

inductive Entry where
  | brand | immutable | next
  deriving Repr, DecidableEq

/-- ValidateUint8Array with access mode WRITE. Bounds checks occur later.
In particular a detached mutable view must still pass this first gate. -/
def enter (table : TypedArrays.Slots) (w : World) (v : Objects.Value) : Entry :=
  match TypedArrays.read table v with
  | none => .brand
  | some (_,view) =>
    if view.element = TypedArrays.Element.uint8 then
      if w.locked view.buffer then .immutable else .next
    else .brand

theorem entered :
    enter table w v = .immutable ↔
      ∃ i view, TypedArrays.read table v = some (i,view) ∧
        view.element = TypedArrays.Element.uint8 ∧ w.locked view.buffer = true := by
  constructor
  · unfold enter
    split
    · intro h; cases h
    next i view s =>
      split
      next yes =>
        split
        next yes' => exact fun _ => ⟨i,view,s,yes,yes'⟩
        · intro h; cases h
      · intro h; cases h
  · rintro ⟨i,view,s,yes,closed⟩
    rw [enter,s]
    dsimp only
    rw [ite_eq_left yes,closed]
    rfl

abbrev Continuation (S A : Type) :=
  Method → Objects.Value → List Objects.Value → World → S → Objects.Completion A × World × S

def invoke (k : Kind) (table : TypedArrays.Slots) (v : Objects.Value) (args : List Objects.Value)
    (resume : Continuation S A) (w : World) (s : S) : Objects.Completion A × World × S :=
  match enter table w v with
  | .brand | .immutable => (.typeError,w,s)
  | .next => resume k.method v args w s

theorem immutable_first
    (closed : enter table w v = .immutable) (k : Kind) (args : List Objects.Value)
    (resume : Continuation S A) (s : S) :
    Uint8Guard.brand table v = true ∧
    TypedArrays.Immutable.check table w.load w.locked .write v = .denied .immutable ∧
    invoke k table v args resume w s = (.typeError,w,s) := by
  obtain ⟨i,view,mem,kind,locked⟩ := entered.mp closed
  refine ⟨?_,TypedArrays.Immutable.write_locked mem locked w.load,?_⟩
  · rw [Uint8Guard.brand,mem]
    exact decide_eq_true kind
  · rw [invoke,closed]

theorem mutable_enter (mem : TypedArrays.read table v = some (i,view))
    (kind : view.element = TypedArrays.Element.uint8)
    (openForWrite : w.locked view.buffer = false)
    (k : Kind) (args : List Objects.Value) (resume : Continuation S A) (s : S) :
    invoke k table v args resume w s = resume k.method v args w s := by
  rw [invoke,enter,mem]
  dsimp only
  rw [ite_eq_left kind,openForWrite]
  rfl

theorem blocked (ok : Prepared .uint8 le xs w) :
    enter (slots .uint8 xs.length) w (.object 3) = .immutable :=
  entered.mpr ⟨3,(full .uint8 xs.length 1).view,rfl,rfl,ok.protectedBytes⟩

end JsProof.Test262.Uint8Immutable
