import FlowClassPrivateFieldsHolder

/-! Resolve the method before evaluating its argument. A private read
    produces an explicit normal or abrupt completion on the current heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateFields.FieldFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open Classes (Address)
open Flow.ObjectEffect (normal normal_iff)

variable {h t : World} {a : Address}

variable {c : Chain} {b b' : Binding} {cmd : Command}

def resolve (c : Chain) (a : Address) :=
  methodOwner (c.layout.receiver a.receiver a.owner) c.fn

theorem resolve_iff {id} :
    Flow.Runs machine (resolve c a) h id t ↔
      ClassPrivateFields.resolve c h a = some id ∧ h = t := by
  rw [resolve,owner_iff]
  constructor
  · rintro ⟨_,_,found,code,rfl,rfl⟩
    exact ⟨GeneratorMeta.repack found (GeneratorMeta.repack code rfl),rfl⟩
  · rintro ⟨seen,rfl⟩
    obtain ⟨_,found,more⟩ := GeneratorMeta.unpack seen
    obtain ⟨_,code,last⟩ := GeneratorMeta.unpack more
    cases last
    exact ⟨_,_,found,code,rfl,rfl⟩

def command (c : Chain) (a : Address) (b : Binding) : Command → ProgramStep Binding
  | .bind decl fresh =>
    (expect decl b.isNone).bind fun _ => box a.receiver fresh
  | .check arg want =>
    (resolve c a).bind fun owner =>
    (expect owner a.owner).bind fun _ =>
    (argument b a arg).bind fun value =>
    (access a c.nested value).bind fun out =>
    (conclude want out).bind fun _ => .done b

theorem command_iff :
    Flow.Runs machine (command c a b cmd) h b' t ↔ Step c a ⟨h,b⟩ cmd ⟨t,b'⟩ := by
  cases cmd with
  | bind decl fresh =>
    rw [command,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,_,test,made⟩
      obtain ⟨declared,rfl⟩ := expect_iff.mp test
      rw [← box_iff.mp made]
      exact .assign declared
    · intro assigned
      cases assigned with
      | assign eq => exact ⟨(),_,expect_iff.mpr ⟨eq,rfl⟩,box_iff.mpr rfl⟩
  | check arg want =>
    rw [command,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨_,_,found,more⟩
      obtain ⟨resolved,rfl⟩ := resolve_iff.mp found
      obtain ⟨⟨⟩,_,bound,more⟩ := Flow.Runs.bind_iff.mp more
      obtain ⟨rfl,rfl⟩ := expect_iff.mp bound
      obtain ⟨_,_,argValue,more⟩ := Flow.Runs.bind_iff.mp more
      obtain ⟨_,_,accessed,more⟩ := Flow.Runs.bind_iff.mp more
      obtain ⟨⟨⟩,_,observed,last⟩ := Flow.Runs.bind_iff.mp more
      cases last
      exact .call resolved (argument_iff.mp argValue) (access_iff.mp accessed)
        (conclude_iff.mp observed)
    · intro ran
      cases ran with
      | @call _ _ _ _ out _ resolved argument access observed =>
        obtain ⟨_,_⟩ := out
        exact ⟨_,_,resolve_iff.mpr ⟨resolved,rfl⟩,Flow.Runs.bind_iff.mpr
          ⟨(),_,expect_iff.mpr ⟨rfl,rfl⟩,Flow.Runs.bind_iff.mpr
            ⟨_,_,argument_iff.mpr argument,Flow.Runs.bind_iff.mpr
              ⟨_,_,access_iff.mpr access,Flow.Runs.bind_iff.mpr
                ⟨(),_,conclude_iff.mpr observed,.done ..⟩⟩⟩⟩⟩

end JsProof.Test262.ClassPrivateFields.FieldFlow
