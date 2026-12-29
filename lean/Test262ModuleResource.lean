import Test262ModuleResourceScopes
import Test262ModuleResourceEffects

/-!
Only three forms are admitted. Standalone scopes have no completion
hook. A local object calls $DONE from its captured method. The
two-module form calls $DONE only after checking the imported cell.
Module syntax, the request and the supplied dependency are checked
together. No additional file or unparsed suffix is ignored.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleResource
open Objects Objects.Resources

open Modules (File)
open ModuleSourceBinding.Read (parse Parsed parsed)

def check : Bool → List File → Bool
  | false,[f] => ModuleSourceBinding.unique [f] && (parse Read.scope f).isSome
  | true,[f] =>
    match parse Read.own f with
    | none => false
    | some h => ModuleSourceBinding.unique [f] && decide (h.site = .self) && valid ⟨f.name,f.name,h⟩
  | true,[f,d] =>
    match parse Read.importer f, parse Read.supplier d with
    | some target, some h => ModuleSourceBinding.unique [f,d] && decide (target = d.name) &&
        decide (h.site = .provider) && valid ⟨f.name,d.name,h⟩
    | _,_ => false
  | _,_ => false

inductive Pass : Bool → List File → Prop where
  | scope : ModuleSourceBinding.unique [f] = true → Parsed Read.scope f s → Scope.Runs s →
      Pass false [f]
  | own : ModuleSourceBinding.unique [f] = true → Parsed Read.own f h → h.site = .self →
      Verified ⟨f.name,f.name,h⟩ → Pass true [f]
  | imported : ModuleSourceBinding.unique [f,d] = true →
      Parsed Read.importer f d.name → Parsed Read.supplier d h → h.site = .provider →
      Verified ⟨f.name,d.name,h⟩ → Pass true [f,d]

theorem sound {hasDone files} (ok : check hasDone files = true) : Pass hasDone files := by
  cases hasDone with
  | false =>
    match files with
    | [f] =>
      rw [check] at ok
      obtain ⟨names,some_⟩ := Bool.and_eq_true_iff.mp ok
      cases r : parse Read.scope f with
      | none => rw [r] at some_; contradiction
      | some s => exact .scope names (parsed r) (Scope.total _)
    | [] | _::_::_ => contradiction
  | true =>
    match files with
    | [f] =>
      rw [check] at ok
      cases r : parse Read.own f with
      | none => rw [r] at ok; contradiction
      | some h =>
        simp only [r,Bool.and_eq_true,decide_eq_true_eq] at ok
        exact .own ok.1.1 (parsed r) ok.1.2 (verified ok.2)
    | [f,d] =>
      rw [check] at ok
      cases r : parse Read.importer f with
      | none => rw [r] at ok; contradiction
      | some target =>
        cases t : parse Read.supplier d with
        | none => rw [r,t] at ok; contradiction
        | some h =>
          simp only [r,t,Bool.and_eq_true,decide_eq_true_eq] at ok
          obtain ⟨⟨⟨names,eq⟩,kind⟩,run⟩ := ok
          subst target
          exact .imported names (parsed r) (parsed t) kind (verified run)
    | [] | _::_::_::_ => contradiction

end JsProof.Test262.ModuleResource
