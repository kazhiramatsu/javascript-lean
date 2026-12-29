import Test262ModuleMirrorScript
import Test262ModuleMirrorJSON

/-!
Two sources, one root namespace import and exactly one requested
dependency. The observed operations distinguish a cold namespace,
a live JavaScript export, and a parsed JSON object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleMirror
open Modules (File)

def check (mode : Mode) (files : List File) : Bool :=
  if mode == .json then validateJSON files else validate mode files

def Pass (mode : Mode) (files : List File) : Prop :=
  if mode == .json then ∃ j id o, JSONPass files j id o
  else ∃ p s xs, ScriptPass mode files p s xs

theorem sound {mode files} (ok : check mode files = true) : Pass mode files := by
  unfold check at ok
  unfold Pass
  split
  next isJSON => rw [ite_eq_left isJSON] at ok; exact validatedJSON ok
  next isJS => rw [ite_eq_right isJS] at ok; exact validated ok

end JsProof.Test262.ModuleMirror
