import Test262ModuleEffects

/-!
Negative controls need evidence that the compared assertion was reached.
An unavailable operation, a parse failure or an unresolved dependency
returns none. Compare against the whole-file checker as well.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleEffects
open ModuleLive
variable {Program Action World : Type} (m : Model Program Action World)
  (parse : List Modules.File → Option (List Program))
  (inspect : Modules.Table → String → World → Action → Option Bool)
  (check : List Modules.File → Bool)

def trace (files : List Modules.File) : Option Bool := do
  let entry::_ := files | none
  let us ← parse files
  let g := projected m us
  let db := database g
  let .ready ← Modules.link db entry.name | none
  let start ← instantiate db g
  let sorted ← plan g entry.name
  let src::prior := sorted.reverse | none
  guard (src.name == entry.name)
  let code ← actionsFor m src us
  let obs::previous := code.reverse | none
  let before ← run m us db (m.start start) prior.reverse
  let mid ← previous.reverse.foldlM (m.step db entry.name) before
  inspect db entry.name mid obs

def probe (files : List Modules.File) : Option Bool :=
  match trace m parse inspect files with
  | none => none
  | some b => if check files = b then some b else none

theorem agrees {files b} (h : probe m parse inspect check files = some b) :
    trace m parse inspect files = some b ∧ check files = b := by
  unfold probe at h
  cases found : trace m parse inspect files with
  | none => rw [found] at h; cases h
  | some result =>
    rw [found] at h
    change (if check files = result then some result else none) = _ at h
    by_cases same : check files = result
    · rw [ite_eq_left same] at h
      cases h
      exact ⟨rfl,same⟩
    · rw [ite_eq_right same] at h; cases h

end JsProof.Test262.ModuleEffects
