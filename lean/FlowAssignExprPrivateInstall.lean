import FlowAssignExprCore
import FlowObjectAccept
import Test262CompoundPrivate

/-!
Install the private field script before evaluation. Declaration and
construction act on the same heap. The public method lookup determines
the private name owner and keeps the exact constructed receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.CompoundPrivateComposition
open Values Objects CompoundPrivate
open GeneratorMeta (V flag num unpack repack guarded)
open Objects.Compound (Operator Binary Actions)
open Flow (Runs)
open Flow.ObjectEffect (normal inspect require prepare lift next)
open Classes (Address Memory)
variable {h t : HeapState} {p : CompoundPrivate.Program} {a : Address}
  {r : Objects.Completion V}

abbrev Code := Flow.Plan HeapState Empty Unit
abbrev Runtime := Flow.System HeapState Empty Unit
abbrev expansion : Flow.Expansion HeapState Empty Unit := Empty.elim

variable {sys : Runtime}

def resolve (p : CompoundPrivate.Program) (receiver : ObjectId) : Code Address :=
  .action (fun h => do
    let id ← Classes.publicMethod h receiver "compoundAssignment"
    let code ← Classes.lookup id h.extra.functions
    return (⟨receiver,code.owner,p.member.label⟩,h)) "unresolved private assignment entry"

def install (p : CompoundPrivate.Program) : Code Address :=
  normal (lift fun h => Classes.declare applyCode h p.decl) fun _ =>
    normal (lift fun h => Classes.construct applyCode h "C") (resolve p)

theorem resolve_iff {receiver : ObjectId} :
    Runs sys (resolve p receiver) h a t ↔
    ∃ id code, Classes.publicMethod h receiver "compoundAssignment" = some id ∧
      Classes.lookup id h.extra.functions = some code ∧
      a = ⟨receiver,code.owner,p.member.label⟩ ∧ h = t := by
  rw [resolve,Runs.action_iff]
  constructor
  · intro hit
    obtain ⟨_,method,hit⟩ := unpack hit
    obtain ⟨_,look,done⟩ := unpack hit
    cases done
    exact ⟨_,_,method,look,rfl,rfl⟩
  · rintro ⟨_,_,method,look,rfl,rfl⟩
    exact repack method (repack look rfl)

theorem install_iff :
    Runs sys (install p) Classes.empty a t ↔ p.Installed a t := by
  rw [install,Flow.ObjectEffect.normal_iff]
  constructor
  · rintro ⟨⟨⟩,_,decl,rest⟩
    obtain ⟨_,_,built,found⟩ := Flow.ObjectEffect.normal_iff.mp rest
    obtain ⟨_,_,method,look,rfl,rfl⟩ := resolve_iff.mp found
    exact ⟨_,_,_,Runs.action_iff.mp decl,Runs.action_iff.mp built,method,look,rfl,rfl⟩
  · obtain ⟨receiver,owner,label⟩ := a
    rintro ⟨_,_,_,decl,built,method,look,eq,name⟩
    refine ⟨(),_,Runs.action_iff.mpr decl,Flow.ObjectEffect.normal_iff.mpr
      ⟨_,_,Runs.action_iff.mpr built,resolve_iff.mpr ⟨_,_,method,look,?_,rfl⟩⟩⟩
    dsimp only at eq name
    rw [eq,name]

end JsProof.Test262.CompoundPrivateComposition
