import Test262ModuleImportValuesEvaluate

/-!
Dynamic import of normal data exports. The observable values follow
from the final module slots. The host can deliver before or after the
caller registers its reaction. Successful observations are independent
of this choice and of the fuel used to evaluate the dependency.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.ModuleImportValues
open ModuleTree (Source World)
open ModuleSourceBinding.Read (parse Parsed parsed)
open ModuleImportReaction (Waits space)

def agree (c : Client) (s : Source) (w : World) :=
  decide (c.target = s.name) && !c.fields.isEmpty && c.fields.all (fun x => field s w x.1 x.2)

def check (chain : Bool) : List Modules.File → Bool
  | [f,g] => Id.run do
    let some c := parse (Read.client chain) f | return false
    let some s := ModuleTree.Read.file g | return false
    let some w := execute s | return false
    return ModuleSourceBinding.unique [f,g] && clean s w && agree c s w
  | _ => false

structure Verified (chain : Bool) (f g : Modules.File) (c : Client) (s : Source) (w : World) : Prop where
  entry : Parsed (Read.client chain) f c
  loaded : ModuleTree.Parsed g s
  names : ModuleSourceBinding.unique [f,g] = true
  target : c.target = s.name
  driven : Finishes s w
  tests : c.fields ≠ []
  values : ∀ x ∈ c.fields, ReadsValue s w x.1 x.2
  delivery : ∀ late, Waits space late chain

def Pass (chain : Bool) (files : List Modules.File) :=
  ∃ f g c s w, files = [f,g] ∧ Verified chain f g c s w

theorem sound {chain files} (ok : check chain files = true) : Pass chain files := by
  match files with
  | [f,g] =>
    rw [check] at ok
    cases read : parse (Read.client chain) f with
    | none => rw [read] at ok; contradiction
    | some c =>
      simp only [read] at ok
      cases child : ModuleTree.Read.file g with
      | none => rw [child] at ok; contradiction
      | some s =>
        simp only [child] at ok
        cases ran : execute s with
        | none => rw [ran] at ok; contradiction
        | some w =>
          rw [ran] at ok
          change (_ && clean s w && agree c s w) = true at ok
          simp only [agree,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
          obtain ⟨⟨names,halt⟩,⟨req,ne⟩,fields⟩ := ok
          refine ⟨f,g,c,s,w,rfl,parsed read,ModuleTree.decoded child,names,req,
            finished ran halt,?_,fun x h => field_ok (ModuleTree.all_checked fields x h),
            fun late => ModuleImportReaction.waits rfl late chain⟩
          intro nil
          rw [nil] at ne
          contradiction
  | [] | [_] | _::_::_::_ => contradiction

theorem Verified.all_runs {chain f g c s w} (h : Verified chain f g c s w) {u}
    (other : ModuleTree.Drives (ModuleTree.context s []) (ModuleTree.initial [s]) u) :
    ∀ x ∈ c.fields, ReadsValue s u x.1 x.2 := by
  cases h.driven.execution.unique other
  exact h.values

end JsProof.Test262.ModuleImportValues
