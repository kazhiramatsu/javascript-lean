import JModelModuleLogic
import JModelModuleRead
import JModelModuleComponentResult
import Test262ModuleComponent

/-!
Read the two append-only files independently in their distinct positions.
Link both dynamic entries against one database. Inspect the async frontier
before and after completion, retaining the back edge and both job orders.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ComponentFile

attribute [local congr] ModuleLogic.witness
open Test262 Test262.ModuleComponent
open Flow (System)

variable {W Q R : Type} {sys : System W Q R} {s : W}
  {files : List Modules.File} {p : ModuleComponent.Program}

def Sources (sys : System W Q R) (s : W) (files : List Modules.File)
    (p : ModuleComponent.Program) :=
  ∃ m a b c d u h f r x y z l i g, files = [m,a,b,c,d,u,h,f] ∧
    ModuleRead.Read sys Read.root m s r s ∧ ModuleRead.Read sys Read.starter a s x s ∧
    ModuleRead.Read sys Read.append b s y s ∧ ModuleRead.Read sys Read.join c s z s ∧
    ModuleRead.Read sys Read.append d s l s ∧ ModuleRead.Read sys Read.middle u s i s ∧
    ModuleRead.Read sys Read.release h s g s ∧ ModuleRead.Read sys Read.shared f s () s ∧
    p = ⟨⟨m.name,r⟩,⟨a.name,x⟩,⟨b.name,y⟩,⟨c.name,z⟩,⟨d.name,l⟩,⟨u.name,i⟩,⟨h.name,g⟩,f.name⟩

theorem sources_iff : Sources sys s files p ↔ Read.Reads files p := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,a,b,c,d,e,f,g,h,rfl⟩
    simp only [ModuleRead.read_iff,and_true] at a b c d e f g h
    exact .graph a b c d e f g h
  · intro h
    cases h with
    | graph a b c d e f g h =>
      exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,
        ModuleRead.read_iff.mpr ⟨a,rfl⟩,ModuleRead.read_iff.mpr ⟨b,rfl⟩,
        ModuleRead.read_iff.mpr ⟨c,rfl⟩,ModuleRead.read_iff.mpr ⟨d,rfl⟩,
        ModuleRead.read_iff.mpr ⟨e,rfl⟩,ModuleRead.read_iff.mpr ⟨f,rfl⟩,
        ModuleRead.read_iff.mpr ⟨g,rfl⟩,ModuleRead.read_iff.mpr ⟨h,rfl⟩,rfl⟩

def GraphObservation (sys : System W Q R) (s : W)
    (files : List Modules.File) : Prop :=
  ∃ p, Sources sys s files p ∧ ModuleSourceBinding.unique files = true ∧ p.shape ∧
    Modules.Links p.db p.root.name .ready ∧ Modules.Links p.db p.root.code.first .ready ∧
    Modules.Links p.db p.root.code.second .ready ∧
    (Absent p p.root.code.first "then" ∧ Absent p p.root.code.second "then") ∧
    Absent p p.middle.code.dep p.middle.code.key ∧ p.middle.code.key ≠ "then" ∧
    Frontier.Collected (p.inputs false) [] [p.middle.code.dep] [p.member.name] ∧
    ComponentResult.Owner p ∧ SyncCheck.Available (p.inputs false) p.middle.code.dep false ∧
    Frontier.Collected (p.inputs true) [] [p.middle.code.dep] [] ∧
    SyncCheck.Answer (p.inputs true) [] [p.middle.code.dep] true ∧
    ComponentResult.AllOrders p

theorem file (sys : System W Q R) (s : W) :
    ModuleComponent.Pass files ↔ GraphObservation sys s files := by
  unfold GraphObservation
  simp only [sources_iff,Frontier.collected_iff,ComponentResult.owner_iff,Frontier.blocked_iff,
    SyncCheck.answer_iff,ComponentResult.orders_iff]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p,h.parsed,h.unique,h.topology,h.linked,h.first,h.second,h.nonthenable,h.missing,
      h.property,h.retained,h.owner,h.denied,h.released,h.allowed,h.assertion⟩
  · rintro ⟨p,read,names,shape,a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨p,read,names,shape,a,b,c,d,e,f,cycle_of_graph shape,g,h,i,j,k,l⟩

end JsProof.JSCert.Registered.ComponentFile
