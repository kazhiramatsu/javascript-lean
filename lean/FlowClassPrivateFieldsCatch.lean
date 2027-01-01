import FlowClassPrivateFieldsReady

/-! A failed private access allocates the caught TypeError object before
    resolving its inherited constructor. Unexpected completions block. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateFields.FieldFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open Classes (Address)
open Flow.ObjectEffect (normal normal_iff)

variable {h t : World} {a : Address}

def materialize : ProgramStep Unit :=
  .read fun h =>
  .write (ClassPrivateBase.materialize h)
    (witness fun u =>
      search u h.nodes.length Classes.constructorKey u.nodes.length = some (some ctor))

theorem materialize_iff :
    Flow.Runs machine materialize h () t ↔ Caught h t := by
  rw [materialize,Flow.Runs.read_iff,Flow.Runs.write_iff,witness_iff]
  constructor
  · rintro ⟨found,rfl⟩
    exact ⟨rfl,search_iff.mpr found⟩
  · rintro ⟨rfl,found⟩
    exact ⟨found.run,rfl⟩

def conclude : Expect → Reply → ProgramStep Unit
  | .type,.typeError => materialize
  | .same d,.normal value => expect value d
  | _,_ => .blocked "unexpected private access completion"

theorem conclude_iff {want out} :
    Flow.Runs machine (conclude want out) h () t ↔ Observes want (out,h) t := by
  cases want <;> cases out
  all_goals first
    | exact expect_iff
    | exact materialize_iff
    | exact ⟨fun bad => (by cases bad),False.elim⟩

end JsProof.Test262.ClassPrivateFields.FieldFlow
