import Test262ClassPrivateFieldsReady
import FlowClassPrivateWitness
import FlowClassDeclare

/-! Class definition and construction precede dispatch. Lookup is repeated
    at each use, on either the class or the prepared instance. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateFields.FieldFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open Classes (Address)
open Flow.ObjectEffect (normal normal_iff)

variable {h t : World} {a : Address}

def methodOwner (i : ObjectId) (name : String) : ProgramStep ObjectId :=
  fetch (fun h => Classes.publicMethod h i name) fun fn =>
  fetch (fun h => Classes.lookup fn h.extra.functions) fun code => .done code.owner

theorem owner_iff {i name owner} :
    Flow.Runs machine (methodOwner i name) h owner t ↔
    ∃ fn code, Classes.publicMethod h i name = some fn ∧
      Classes.lookup fn h.extra.functions = some code ∧ code.owner = owner ∧ h = t := by
  rw [methodOwner,fetch_iff]
  constructor
  · rintro ⟨_,found,more⟩
    obtain ⟨_,bound,last⟩ := fetch_iff.mp more
    exact ⟨_,_,found,bound,Flow.Runs.done_iff.mp last⟩
  · rintro ⟨_,_,found,bound,rfl,rfl⟩
    exact ⟨_,found,fetch_iff.mpr ⟨_,bound,.done ..⟩⟩

def install (l : Layout) : ProgramStep Address :=
  normal (declaration 4 l.decl) fun _ =>
  normal (make 4 "C") fun i =>
  fetch (fun h => Classes.bound h "C") fun owner =>
  (methodOwner (l.receiver i owner) l.fn).bind fun actual =>
  (expect actual owner).bind fun _ =>
  let a : Address := ⟨i,owner,l.label⟩
  (witness fun h => Classes.findSlot h a = some (.field l.initial)).bind fun _ =>
  .done a

theorem install_iff {l} :
    Flow.Runs machine (install l) ClassPrivateBase.standard a t ↔ Ready l a t := by
  rw [install,normal_iff]
  constructor
  · rintro ⟨⟨⟩,_,initial,more⟩
    obtain ⟨_,_,made,more⟩ := normal_iff.mp more
    obtain ⟨_,bound,more⟩ := fetch_iff.mp more
    obtain ⟨_,_,found,more⟩ := Flow.Runs.bind_iff.mp more
    obtain ⟨_,_,method,code,rfl,rfl⟩ := owner_iff.mp found
    obtain ⟨⟨⟩,_,tested,more⟩ := Flow.Runs.bind_iff.mp more
    obtain ⟨rfl,rfl⟩ := expect_iff.mp tested
    obtain ⟨present,last⟩ := (claim_bind (witness_iff _)).mp more
    cases last
    exact ⟨_,_,_,(declaration_iff ..).mp initial,(make_iff ..).mp made,
      bound,method,code,rfl,rfl,present⟩
  · cases a with
    | mk i owner name =>
      rintro ⟨_,_,code,initial,made,bound,method,closed,eq,label,present⟩
      change name = l.label at label
      subst name
      exact ⟨(),_,(declaration_iff ..).mpr initial,normal_iff.mpr
        ⟨_,_,(make_iff ..).mpr made,fetch_iff.mpr ⟨_,bound,Flow.Runs.bind_iff.mpr
          ⟨_,_,owner_iff.mpr ⟨_,_,method,closed,eq,rfl⟩,Flow.Runs.bind_iff.mpr
            ⟨(),_,expect_iff.mpr ⟨rfl,rfl⟩,(claim_bind (witness_iff _)).mpr ⟨present,.done ..⟩⟩⟩⟩⟩⟩

end JsProof.Test262.ClassPrivateFields.FieldFlow
