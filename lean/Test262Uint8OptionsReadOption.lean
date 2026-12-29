import Test262Uint8Decode

/-!
Options must already be valid primitive strings. They cannot be coerced by invoking arbitrary object methods. Getter calls remain observable and feed the actual decoder.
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

inductive Slot where
  | alphabet | last
  deriving Repr, DecidableEq, Lean.ToExpr

def Slot.name : Slot → String
  | .alphabet => "alphabet"
  | .last => "lastChunkHandling"

def Slot.index : Slot → Nat
  | .alphabet => 2
  | .last => 3

def Slot.fields (k : Slot) (v : Field) : Fields :=
  match k with
  | .alphabet => {alphabet := v}
  | .last => {second := v}

def Slot.request (k : Slot) (dst : Option Target) (s : Text) (v : Field) (log : List Nat := []) :
    Request := ⟨dst,s,some (k.fields v),log⟩

def rejected (k : Slot) (dst : Option Target) (s : Text) (v : Field) :=
  let q := k.request dst s v
  Checked q (.typeError,q.initial)

theorem rejected_object (k : Slot) (dst : Option Target) (s : Text)
    (bad : v = .poison ∨ ∃ t, v = .wrapper t) : rejected k dst s v := by
  apply Uint8Decode.read_iff.mp
  rcases bad with rfl | ⟨t,rfl⟩ <;> cases dst <;> cases k <;> rfl

theorem option_read (k : Slot) (dst : Option Target) (s : Text)
    (bad : v = .poison ∨ ∃ t, v = .wrapper t) :
    let q := k.request dst s v
    Uint8Guard.Reads q.method q.env.call 1 0 q.initial (.typeError,q.initial) := by
  apply Uint8Guard.objectOptions_iff.mp
  rcases bad with rfl | ⟨t,rfl⟩ <;> cases dst <;> cases k <;> rfl

def Slot.success (k : Slot) (dst : Option Target) (s t : Text) :=
  k.request dst s (.getter t none) [k.index]

theorem getter (k : Slot) (dst : Option Target) (s t : Text) :
    let q := k.success dst s t
    Get q.env.call q.initial 0 (Uint8Guard.key k.name) (.object 0) 1
      (.normal (.primitive (.text t)),{q.initial with extra := Memory.mk q.data [k.index]}) := by
  apply get_iff.mpr
  cases dst <;> cases k <;> rfl

theorem first_abrupt (dst : Option Target) (s : Text) :
    let q := Request.mk dst s (some ⟨.poison,.getter s none⟩) []
    Checked q (.typeError,q.initial) := by
  apply Uint8Decode.read_iff.mp
  cases dst <;> rfl

theorem once (k : Slot) (completed : Called (k.success dst s t) out) :
    let q := k.success dst s t
    ∃ c h, Checked q (.normal ⟨c,q.view⟩,h) ∧
      h.extra = Memory.mk q.data [k.index] := by
  obtain ⟨_,c,_,⟨h,entry,final⟩,_⟩ := completed
  exact ⟨c,h,entry,final⟩

end JsProof.Test262.Uint8Options
