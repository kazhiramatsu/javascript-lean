import Test262ModuleObjectRead

/-!
Three singleton graphs. The first has a self-edge. The class cases
perform property access on the initialized heap and compare the result
to the value parsed from the assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
namespace JsProof.Test262.ModuleObject
open Objects
open GeneratorMeta (ascii key)

open Values
open Modules (File)

def accepts (name : String) : Term → Bool
  | .prevent target => decide (name = target) && Forward.ready name
  | .exported text => decide (DefaultClass.label = text)
  | .capture _ n k => decide (Number.ofNat n = Number.ofNat k)

inductive Evaluates (name : String) : Term → Prop where
  | prevent : Forward.Verified name → Evaluates name (.prevent name)
  | exported :
    (∀ calls, DefaultClass.run calls = some DefaultClass.completed) →
    DefaultClass.completed.extra = some (.primitive (.text text)) →
    (∀ calls, Get calls DefaultClass.completed 0 DefaultClass.field (.object 0) 1
      (.normal (.primitive (.text text)),DefaultClass.completed)) →
    Evaluates name (.exported text)
  | capture :
    Capture.run label (.number (.ofNat n)) =
      some (.normal (.number (.ofNat k)),Capture.inner (Capture.initialized label (.number (.ofNat n)))) →
    Evaluates name (.capture label n k)

theorem evaluated {name a} (ok : accepts name a = true) : Evaluates name a := by
  cases a with
  | prevent target =>
    simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [← ok.1]
    exact .prevent (Forward.verified ok.2)
  | exported text =>
    have same : DefaultClass.label = text := of_decide_eq_true ok
    rw [← same]
    exact .exported DefaultClass.ran rfl (fun calls => (DefaultClass.observed calls).2.1)
  | capture label n k =>
    have eq : Number.ofNat n = Number.ofNat k := of_decide_eq_true ok
    apply Evaluates.capture
    rw [← eq]
    exact Capture.ran _ _

def check : List File → Bool
  | [f] =>
    match Read.parse f with
    | none => false
    | some a => ModuleSourceBinding.unique [f] && accepts f.name a
  | _ => false

inductive Pass : List File → Prop where
  | parsed : ModuleSourceBinding.unique [f] = true → Read.Parsed f a → Evaluates f.name a → Pass [f]

theorem sound {files} (ok : check files = true) : Pass files := by
  match files with
  | [f] =>
    rw [check] at ok
    cases h : Read.parse f with
    | none => rw [h] at ok; contradiction
    | some a =>
      simp only [h,Bool.and_eq_true] at ok
      exact .parsed ok.1 (Read.parsed h) (evaluated ok.2)
  | [] | _::_::_ => contradiction

end JsProof.Test262.ModuleObject
