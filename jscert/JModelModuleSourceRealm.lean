import JModelModuleSourceSlot
import JModelModuleRead

/-!
AbstractModuleSource is obtained from the host hook in the supplied
realm. Each source starts from that realm. Data and accessor helpers
perform destructive probes, while every construction with any target
and arguments is required to throw and leave the input heap intact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SourceRealm
open Test262 Test262.ModuleSourceRealm
open GeneratorMeta (Store V key)
open PropertyComposition (Invocation)
open Flow (Runs Plan)
open SourceSlots (Machine)

variable {sys : Machine} {helper : Bool} {q : ModuleSourceRealm.Query}

def construct (target : Objects.ObjectId) (args : List V) :
    Plan Store PropertyComposition.Invocation Unit (Objects.Completion V) :=
  .action (fun h => some (ModuleSourceRealm.construct target args h)) "abstract source constructor"

def Examined (sys : Machine) : ModuleSourceRealm.Query → Prop
  | .data f d =>
    (∃ obj, realm.node f.holder = some obj ∧ obj.own f.slot.key = some d) ∧
      SourceSlots.Checked sys call realm f.holder f.slot
  | .parent i j => (realm.node i).bind Objects.Object.prototype = some j
  | .construct name => name = "TypeError" ∧
    ∀ target args h, Runs sys (construct target args) h .typeError h
  | .accessor name => name = typeName tagGetter ∧ SourceSlots.Tag sys

theorem examined_iff : Examined sys q ↔ q.Verified := by
  cases q with
  | data f d =>
    rw [Examined,Query.Verified,Field.Probed,SourceSlots.checked_iff]
  | parent i j =>
    constructor
    · intro h
      rw [Examined] at h
      obtain ⟨obj,hit,result⟩ := Objects.Assign.bind_some_iff.mp h
      exact ⟨obj,hit,result⟩
    · rintro ⟨obj,hit,result⟩
      rw [Examined,hit]
      exact result
  | construct name =>
    constructor
    · rintro ⟨label,bad⟩
      exact ⟨label,fun t a h => Option.some.inj (Runs.action_iff.mp (bad t a h))⟩
    · rintro ⟨label,bad⟩
      exact ⟨label,fun t a h => Runs.action_iff.mpr (congrArg some (bad t a h))⟩
  | accessor => rw [Examined,Query.Verified,SourceSlots.tag_iff]

def Observed (sys : Machine) (helper : Bool) (_ : Modules.File) (p : ModuleSourceRealm.Program) :
    Prop :=
  Runs sys (SourceSlots.read host (key "AbstractModuleSource")) realm (.normal (.object abstractCtor)) realm ∧
  callable abstractCtor = true ∧ p.ctorType = typeName abstractCtor ∧
  p.query.helper = helper ∧ Examined sys p.query

def GraphObservation (sys : Machine)
    (helper : Bool) (files : List Modules.File) : Prop :=
  ModuleRead.Single sys realm Read.parse files (Observed sys helper)

theorem file (sys : Machine) {files : List Modules.File} :
    ModuleSourceRealm.Pass helper files ↔ GraphObservation sys helper files := by
  unfold GraphObservation
  rw [ModuleRead.single_iff]
  constructor
  · rintro ⟨f,p,order,h⟩
    exact ⟨f,p,order,h.parsed,SourceSlots.read_iff.mpr h.binding,h.callableType.1,h.callableType.2,
      h.includes,examined_iff.mpr h.result⟩
  · rintro ⟨f,p,order,parse,binding,callable,kind,includes,observed⟩
    exact ⟨f,p,order,parse,SourceSlots.read_iff.mp binding,⟨callable,kind⟩,includes,
      examined_iff.mp observed⟩

end JsProof.JSCert.Registered.SourceRealm
