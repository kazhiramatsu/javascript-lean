import Test262ModuleImportFailureRun

/-!
A dynamic import that rejects during a declaration initializer. The
caller distinguishes the success and rejection callbacks, checks the
exact error family and message, and reports a single normal completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.ModuleImportFailure
open Modules (File)
open ModuleSourceBinding.Read (parse Parsed parsed)
open ModuleLive (Env)

def check : List File → Bool
  | [f,g] => Id.run do
    let some c := parse Read.client f | return false
    let some items := parse Read.body g | return false
    let some s := initial g.name items | return false
    return ModuleSourceBinding.unique [f,g] && decide (c.request = g.name) &&
      Modules.admissible (ModuleLive.record (moduleSource g.name items).code) &&
      decide (Modules.link (db g.name items) g.name = some .ready) &&
      checkRun g.name c.message s items
  | _ => false

structure Verified (f g : File) (c : Client) (items : List Item) (s t : Env) : Prop where
  entry : Parsed Read.client f c
  child : Parsed Read.body g items
  unique : ModuleSourceBinding.unique [f,g] = true
  requested : c.request = g.name
  valid : Modules.admissible (ModuleLive.record (moduleSource g.name items).code) = true
  linked : Modules.Links (db g.name items) g.name .ready
  allocated : initial g.name items = some s
  cause : Aborts g.name c.message s items t
  observed : ObservedError c.message
  done : ∀ late, ModuleImportReaction.Waits failed late true

def Pass (files : List File) :=
  ∃ f g c items s t, files = [f,g] ∧ Verified f g c items s t

theorem sound {files} (ok : check files = true) : Pass files := by
  match files with
  | [f,g] =>
    rw [check] at ok
    cases read : parse Read.client f with
    | none => rw [read] at ok; contradiction
    | some c =>
      simp only [read] at ok
      cases child : parse Read.body g with
      | none => rw [child] at ok; contradiction
      | some items =>
        simp only [child] at ok
        cases created : initial g.name items with
        | none => rw [created] at ok; contradiction
        | some s =>
          rw [created] at ok
          change (_ && _ && _ && _ && checkRun g.name c.message s items) = true at ok
          simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
          obtain ⟨⟨⟨⟨names,req⟩,valid⟩,linked⟩,done⟩ := ok
          obtain ⟨t,abrupt⟩ := aborted done
          exact ⟨f,g,c,items,s,t,rfl,parsed read,parsed child,names,req,valid,
            Modules.link_sound linked,created,abrupt,observed_error c.message,
            fun late => ModuleImportReaction.waits rfl late true⟩
  | [] | [_] | _::_::_::_ => contradiction

end JsProof.Test262.ModuleImportFailure
