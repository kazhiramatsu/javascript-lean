import FlowAsyncElementsCallback
import Test262AsyncClassAll

/-! Both layouts share private slots and concrete class creation.
    A generator forwarder installs an accessor. An ordinary async
    forwarder installs a data property holding a function. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncClassAllComposition
open Values Classes
open Classes.PrivateGenerator (Table)
open AsyncClassAll (Flavor Argument Work Batch Ledger Machine)
open Flow (Runs)

open Classes.ClassFlow
open AsyncElementsComposition (install install_iff installed_back require instantiate
  instantiate_iff instantiate_exact following resolve_back)
open Classes.PrivateGenerator (Subject installMethod)
open AsyncClassAll (installForwarder Ready)

def layout (kind : Flavor) (q : Subject) : ProgramStep Table :=
  require (q.members.valid && q.decl.checked) <|
    choose (Fields.resolveAll [] q.members.fields) fun items =>
      Flow.ObjectEffect.normal (declaration 1 q.decl) fun _ =>
        fetch (fun s => Classes.lookup q.cls s.extra.classes) fun cls =>
          (install (installMethod cls.ctor) {} q.members.methods).bind fun table =>
          (install (installForwarder kind cls.ctor) table q.members.getters).bind fun all =>
          (instantiate [] q.cls items (some q.instanceName)).bind fun _ => .done all

variable {kind : Flavor} {q : Subject} {table : Table} {h : Store}

theorem layout_iff : Runs machine (layout kind q) empty table h ↔ Ready kind q ⟨table,h⟩ := by
  rw [layout,require]
  split
  next checked =>
    rw [choose_iff]
    constructor
    · rintro ⟨items,resolved,rest⟩
      obtain ⟨⟨⟩,declared,create,tail⟩ := Flow.ObjectEffect.normal_iff.mp rest
      rw [fetch,Runs.read_iff,choose_iff] at tail
      obtain ⟨cls,found,action⟩ := tail
      obtain ⟨mt,mh,methods,action⟩ := Runs.bind_iff.mp action
      obtain ⟨gt,gh,getters,action⟩ := Runs.bind_iff.mp action
      obtain ⟨⟨⟩,last,make,done⟩ := Runs.bind_iff.mp action
      cases done
      rw [Bool.and_eq_true] at checked
      exact ⟨checked.1,checked.2,items,declared,cls,⟨mt,mh⟩,⟨table,gh⟩,Fields.resolution resolved,
        (declaration_iff _ _).mp create,found,install_iff.mp methods,install_iff.mp getters,
        instantiate_iff.mp make,rfl⟩
    · rintro ⟨_,_,items,declared,cls,⟨mt,mh⟩,⟨gt,gh⟩,r,c,f,m,g,i,eq⟩
      change table = gt at eq
      subst gt
      exact ⟨items,resolve_back r,Flow.ObjectEffect.normal_iff.mpr
        ⟨(),_,(declaration_iff _ _).mpr c,.read (choose_iff.mpr
          ⟨cls,f,Runs.bind_iff.mpr ⟨mt,mh,install_iff.mpr m,
            Runs.bind_iff.mpr ⟨table,gh,install_iff.mpr g,
              Runs.bind_iff.mpr ⟨(),h,instantiate_iff.mpr i,.done⟩⟩⟩⟩)⟩⟩
  next bad =>
    constructor
    · intro run; cases run
    · exact fun ok => False.elim (bad ((Bool.and_eq_true _ _).mpr ⟨ok.1,ok.2.1⟩))

theorem layout_exact :
    Runs machine (layout kind q) empty table h ↔
      AsyncClassAll.instantiate kind q = some ⟨table,h⟩ := by
  rw [layout_iff]
  constructor
  · rintro ⟨valid,checked,items,declared,cls,methods,forwarders,r,c,f,m,g,i,eq⟩
    have ready : (q.members.valid && q.decl.checked) = true :=
      (Bool.and_eq_true _ _).mpr ⟨valid,checked⟩
    unfold AsyncClassAll.instantiate
    apply following (show guard _ = (some () : Option Unit) from
      by rw [guard,ite_eq_left ready]; rfl)
    apply following (resolve_back r)
    apply following c
    apply following f
    apply following (installed_back m)
    apply following (installed_back g)
    apply following ((instantiate_exact _ _ _ _).mp (instantiate_iff.mpr i))
    change table = forwarders.table at eq
    subst table
    rfl
  · exact AsyncClassAll.ready

end JsProof.Test262.AsyncClassAllComposition
