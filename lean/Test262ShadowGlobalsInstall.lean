import Test262ShadowGlobalsAvailable

/-!
SetDefaultGlobalBindings and host availability are independent of the
identity of a realm's constructors. The visible names are compared by value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowGlobals
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)

abbrev Bindings := Text → Objects.Value

def attributes (value : Bindings) (name : Text) :=
  Descriptor.data (value name) (free name) false (free name)

/-- A projection of SetDefaultGlobalBindings to names, values and attributes.
No dependence on snapshot order. Host properties remain configurable. -/
def install (value : Bindings) (expose : Text → Bool) (extra : Object) :
    List Text → Object
  | [] => extra
  | k::ks =>
    let inner := install value expose extra ks
    if expose k then inner.put (.string k) (attributes value k) else inner

theorem installed {keys : List Text} {expose : Text → Bool}
    (value : Bindings) (extra : Object) (mem : k ∈ keys) (yes : expose k = true) :
    (install value expose extra keys).own (.string k) = some (attributes value k) := by
  induction keys with
  | nil => cases mem
  | cons x xs ih =>
    rw [install]
    by_cases eq : k = x
    · cases eq
      rw [yes]
      exact Object.own_put ..
    · have rest : k ∈ xs := by
        cases mem with
        | head => exact (eq rfl).elim
        | tail _ hit => exact hit
      cases expose x with
      | false => exact ih rest
      | true =>
        have ne : Key.string k ≠ .string x := fun e => by cases e; exact eq rfl
        exact Eq.trans (Object.own_put_other _ ne _) (ih rest)

theorem conforming (value : Bindings) (expose : Text → Bool)
    (allow : Policy extra) (keys : List Text) :
    Policy (install value expose extra keys) := by
  induction keys with
  | nil => exact allow
  | cons k ks ih =>
    rw [install]
    cases showKey : expose k with
    | false => exact ih
    | true =>
      change Policy ((install value expose extra ks).put (.string k) (attributes value k))
      intro x d enabled seen
      by_cases eq : Key.string x = .string k
      · cases eq
        rw [Object.own_put] at seen
        cases seen
        exact enabled
      · rw [Object.own_put_other _ eq] at seen
        exact ih _ _ enabled seen

theorem comparison (value : Bindings) (extra : Object)
    (visible expose : Text → Bool) (compatible : ∀ k ∈ catalogue,
      visible k = true → expose k = true) :
    (catalogue.filter visible).filter (own (install value expose extra catalogue)) =
      catalogue.filter visible := by
  apply filters
  intro k mem yes
  exact ⟨_, installed value extra mem (compatible _ mem yes)⟩

end JsProof.Test262.ShadowGlobals
