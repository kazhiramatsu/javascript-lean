import Test262Uint8StoreParse
import Test262MethodExtensions
import Test262Constructors
import ObjectRules

/-!
ECMA-262 2026 §23.3. Binding and construction use the existing 2026 method registry. A member expression on a fresh Uint8Array is resolved to the intrinsic prototype path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Guard
open JsProof.Values JsProof.Objects

inductive Method where
  | fromHex | fromBase64 | setFromHex | setFromBase64 | toHex | toBase64
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.factory : Method → Bool
  | .fromHex | .fromBase64 => true
  | _ => false

def Method.decoding : Method → Bool
  | .toHex | .toBase64 => false
  | _ => true

def Method.base64 : Method → Bool
  | .fromBase64 | .setFromBase64 | .toBase64 => true
  | _ => false

def Method.key : Method → String
  | .fromHex => "fromHex"
  | .fromBase64 => "fromBase64"
  | .setFromHex => "setFromHex"
  | .setFromBase64 => "setFromBase64"
  | .toHex => "toHex"
  | .toBase64 => "toBase64"

def methods : List Method := [.fromHex,.fromBase64,.setFromHex,.setFromBase64,.toHex,.toBase64]

def Method.entry (m : Method) : Properties.Method :=
  let path := if m.factory then ["Uint8Array"] else ["Uint8Array","prototype"]
  ⟨path,m.key,m.key,if m.decoding then 1 else 0⟩

def Method.path (m : Method) : Constructors.Path :=
  ⟨"Uint8Array",if m.factory then [m.key] else ["prototype",m.key]⟩

def Method.attempt (m : Method) : Constructors.Attempt :=
  ⟨none,.function,m.path,if m.decoding then [.literal (.text [])] else [],none⟩

open Constructors (Binds Callable Constructible HelperReturns EvaluateNew)

theorem bound (m : Method) : Binds MethodExtensions.edition26 m.path.names m.entry := by
  apply Constructors.lookup_iff.mp
  cases m <;> rfl

theorem nonconstructor (m : Method) :
    HelperReturns (.method m.entry) false ∧ ¬ Constructible (.method m.entry) :=
  ⟨Constructors.helper_false _,Constructors.method_not_constructor _⟩

theorem new_rejected (m : Method) (now : Number) (start : Nat) :
    EvaluateNew MethodExtensions.edition26 now m.attempt start .typeError start := by
  have ok : m.attempt.check MethodExtensions.edition26 = true := by cases m <;> rfl
  have step := Constructors.Attempt.run ok now start
  cases m <;> exact step

def brand (slots : TypedArrays.Slots) (x : Objects.Value) :=
  match TypedArrays.read slots x with
  | some (_,view) => decide (view.element = TypedArrays.Element.uint8)
  | none => false

theorem brand_iff :
    brand slots x = true ↔ ∃ id v, x = .object id ∧ slots id = some v ∧ v.element = TypedArrays.Element.uint8 := by
  constructor
  · intro ok
    rw [brand] at ok
    split at ok
    next id view read =>
      obtain ⟨yes,mem⟩ := TypedArrays.read_iff.mp read
      exact ⟨id,view,yes,mem,of_decide_eq_true ok⟩
    · cases ok
  · rintro ⟨id,v,rfl,slot,kind⟩
    rw [brand,TypedArrays.read,slot,Option.map_some]
    exact decide_eq_true kind

/-- A strict primitive String test, with no ToString or valueOf call. -/
def textInput : Objects.Value → Bool
  | .primitive (.text _) => true
  | _ => false

def accepts (m : Method) (slots : TypedArrays.Slots) (receiver input : Objects.Value) :=
  (m.factory || brand slots receiver) && (!m.decoding || textInput input)

end JsProof.Test262.Uint8Guard
