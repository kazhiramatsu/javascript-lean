import JModelArraySpeciesCtor

/-! The same constructor plan can supply both callback and copy methods.
Lookup and fallback creation use the standard species operations. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.SpeciesPropertyVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence)
open Test262.SpeciesProperties (Constructor Property Store Realm State V Installed)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)

open Test262.SpeciesEditProperties (ops)

def methods (c : Constructor) (actor : ObjectId) : Flow.SpeciesChoice.Methods State Empty Empty :=
  { SpeciesScripts.SpeciesFlow.methods with
    construct := fun i n =>
      if i = actor then SpeciesPropertyVM.construct c i n else .blocked "unexpected constructor" }

theorem models (c actor) : Flow.SpeciesChoice.Models machine (methods c actor) (ops c actor) := by
  refine ⟨SpeciesScripts.SpeciesFlow.models.isArray,SpeciesScripts.SpeciesFlow.models.get,SpeciesScripts.SpeciesFlow.models.fresh,?_⟩
  intro i n h out t
  rw [Flow.Linear.runs_iff]
  dsimp only [methods,ops]
  by_cases yes : i = actor
  · rw [ite_eq_left yes,ite_eq_left yes,construct_effect]
  · rw [ite_eq_right yes,ite_eq_right yes]
    rfl

def allocate (c : Constructor) (actor source n : Nat) : ResultCode ObjectId :=
  Flow.SpeciesChoice.create (methods c actor) (ops c actor) source n

theorem allocate_effect (c actor source n h) :
    effect (allocate c actor source n) h = ArraySpecies.create (ops c actor) h source n :=
  Flow.Linear.effect_of_implements (Flow.SpeciesChoice.create_iff (models c actor) source n) h

theorem enters {p : SpeciesProperties.Plan} {h t u v s : Realm} {holder size : Nat}
    {out : Objects.Completion ObjectId}
    (array : SpeciesScripts.isArray h p.source = some (.normal true,t))
    (ctor : SpeciesScripts.get t p.source ArraySpecies.ctorKey = some (.normal (.object holder),u))
    (consult : ArraySpecies.skip p.species u holder = false)
    (actor : SpeciesScripts.get u holder ArraySpecies.speciesKey = some (.normal (.object p.actor),v)) :
    Flow.VM.Trace Flow.Linear.expansion
      (Flow.VM.start (allocate p.ctor p.actor p.source size) h)
      (Flow.VM.start (.done out) s) ↔
    Flow.VM.Trace Flow.Linear.expansion
      (Flow.VM.start (construct p.ctor p.actor size) v)
      (Flow.VM.start (.done out) s) := by
  rw [Flow.Linear.trace_iff,allocate_effect,Flow.VM.execution_iff,construct_iff]
  exact SpeciesProperties.reaches_constructor array ctor consult actor

end JsProof.JSCert.Registered.SpeciesPropertyVM
