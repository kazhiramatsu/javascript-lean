import Test262Uint8FactoryHeap

/-!
Use the fixed intrinsic from the chosen method, independent of the caller-supplied receiver. Both fresh output and SyntaxError leave the subclass construction counter unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Factory
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open Uint8Guard (Method key)

def invoke (m : Format) (receiver : Objects.Value) (s : Text) : Option Output :=
  if Uint8Guard.accepts m.method (fun _ => none) receiver (.primitive (.text s)) then
    match m with
    | .hex => Uint8Hex.run (.fromHex s)
    | .base64 => Uint8Decode.run ⟨none,s,none,[]⟩
  else none

def Factory : Format → Text → Output → Prop
  | .hex,s => Uint8Hex.Called (.fromHex s)
  | .base64,s => Uint8Decode.Called ⟨none,s,none,[]⟩

theorem invoke_iff : invoke m receiver s = some out ↔ Factory m s out := by
  cases m with
  | hex => exact Uint8Hex.call_iff (q := .fromHex s) (out := out)
  | base64 => exact Uint8Decode.call_iff (q := ⟨none,s,none,[]⟩) (out := out)

theorem independent (m : Format) (s : Text) (a b : Objects.Value) :
    invoke m a s = invoke m b s := by cases m <;> rfl

theorem Factory.bytes (called : Factory m s (.fresh xs)) : Viewed (.full xs) := by
  cases m with
  | hex =>
    change Uint8Hex.Called (.fromHex s) _ at called
    cases called with
    | factory _ _ created => cases created with | success _ ok => exact ok
  | base64 => exact (Uint8Decode.Called.new_array called).2

def dispatch (m : Format) (receiver : Objects.Value) (s : Text) (h : World) :
    Option (Objects.Outcome Memory Objects.Value) := do
  match ← invoke m receiver s with
  | .fresh xs => some (.normal (.object h.nodes.length),make h xs)
  | .syntax none =>
    let (e,t) := h.allocate {}
    some (.throwValue (.object e),t)
  | _ => none

theorem allocate (ok : Factory m s (.fresh xs)) (r : Objects.Value) (h : World) :
    dispatch m r s h = some (.normal (.object h.nodes.length),make h xs) := by
  rw [dispatch,invoke_iff.mpr ok]
  rfl

theorem receiver_irrelevant (m : Format) (s : Text) (a b : Objects.Value) (h : World) :
    dispatch m a s h = dispatch m b s h := by
  rw [dispatch,dispatch,independent m s a b]

theorem unchanged (ok : dispatch m r s h = some (out,t)) :
    t.extra.constructed = h.extra.constructed := by
  rw [dispatch] at ok
  obtain ⟨result,_,done⟩ := GeneratorMeta.unpack ok
  cases result with
  | fresh => cases done; rfl
  | «syntax» v => cases v with
    | none => cases done; rfl
    | some => cases done
  | _ => cases done

theorem never_trap (m : Format) (s : Text) (r : Objects.Value) (h : World) :
    dispatch m r s h ≠ some (trap h) := by
  intro bad
  have changed := unchanged bad
  exact Nat.succ_ne_self _ changed

end JsProof.Test262.Uint8Factory
