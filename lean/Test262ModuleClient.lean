import Test262ModuleClientRun

/-!
Scripts with similar text cannot stand in for these clients. The module
goal uses strict bindings, top-level Await and the supplied helper set.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleClient
open Modules (File)
open ModuleSourceBinding.Read (parse Parsed parsed)
open ModuleImportReaction (normal Waits)
open Values

def Program.accepts : Program → Bool
  | .declaration _ result expected => Harness.same (.text expected) (.text result)
  | .helper | .noDone _ | .guarded _ _ => true

inductive Observed : Program → Prop where
  | helper : Helper.run true (some Helper.empty) 0 = (.reaction normal [],1) →
      Waits normal true false → Observed .helper
  | noDone (msg) :
      Helper.run false (some Helper.poison) 0 = (.testError,0) →
      (∀ call : Objects.Calls Unit, Objects.Get call Helper.failed.2 Helper.failed.1
        (GeneratorMeta.key "constructor") (.object Helper.failed.1) 2
        (.normal (.object 1),Helper.failed.2)) →
      Observed (.noDone msg)
  | declaration : Decl.Observed name result expected →
      Observed (.declaration name result expected)
  | guarded (first more) : Skipped (first :: more) →
      (∀ (S : Type) (h : Clause → TryFlow.Handler S Datum) (s : S),
        execute h (first :: more) s = some s) →
      Observed (.guarded first more)

theorem observed {p : Program} (ok : p.accepts = true) : Observed p := by
  cases p with
  | helper =>
    have call : Helper.empty 0 = (.promise (.fulfilled (.scalar .undef)),1) := rfl
    exact .helper (Helper.success call).1 (Helper.success call).2
  | noDone msg => exact .noDone msg (Helper.bypass _ _) Helper.caught
  | declaration name _ _ => exact .declaration (Decl.observed name ok)
  | guarded c cs => exact .guarded c cs (skipped _) (fun _ h s => untouched h _ s)

def check (k : Kind) : List File → Bool
  | [f] => (parse (Read.read k) f).any Program.accepts
  | _ => false

def Pass (k : Kind) (files : List File) : Prop :=
  ∃ f p, files = [f] ∧ Parsed (Read.read k) f p ∧ Observed p

theorem sound {k files} (ok : check k files = true) : Pass k files := by
  match files with
  | [f] =>
    rw [check] at ok
    cases h : parse (Read.read k) f with
    | none => rw [h] at ok; contradiction
    | some p =>
      rw [h] at ok
      exact ⟨f,p,rfl,parsed h,observed ok⟩
  | [] | _::_::_ => contradiction

end JsProof.Test262.ModuleClient
