import FlowAsyncElementsSubject

/-! The private method table is a value threaded through installation.
    Install the methods before their public getters. The instance heap
    changes without replacing that lexical table. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

open Classes.PrivateGenerator (Table World InstalledAll installMethod installGetter)
variable {h t u : Store}

variable {A : Type} {op : World → A → Option World}

def install (op : World → A → Option World) (table : Table) : List A → ProgramStep Table
  | [] => .done table
  | x :: xs => fetch (fun h => op ⟨table,h⟩ x) fun w =>
      .write w.heap (install op w.table xs)

theorem install_iff {table after : Table} {xs : List A} :
    Runs machine (install op table xs) h after t ↔
      InstalledAll op ⟨table,h⟩ xs ⟨after,t⟩ := by
  induction xs generalizing table h with
  | nil =>
    constructor
    · intro run
      cases run
      exact .done
    · intro ok
      cases ok
      exact .done
  | cons x xs ih =>
    rw [install,fetch,Runs.read_iff,choose_iff]
    constructor
    · rintro ⟨next,step,tail⟩
      exact .next step (ih.mp (Runs.write_iff.mp tail))
    · intro all
      cases all with
      | next first more => exact ⟨_,first,.write (ih.mpr more)⟩

theorem installed_back {w next : World} {xs : List A} (ok : InstalledAll op w xs next) :
    PrivateGenerator.installAll op w xs = some next := by
  induction ok with
  | done => rfl
  | next step _ ih => exact following step ih

def prepare (q : PrivateGenerator.Subject) : ProgramStep Table :=
  require (q.members.valid && q.decl.checked) <|
    choose (Fields.resolveAll [] q.members.fields) fun items =>
      Flow.ObjectEffect.normal (declaration 1 q.decl) fun _ =>
        fetch (fun s => Classes.lookup q.cls s.extra.classes) fun cls =>
          (install (installMethod cls.ctor) {} q.members.methods).bind fun table =>
          (install (installGetter cls.ctor) table q.members.getters).bind fun ready =>
          (instantiate [] q.cls items (some q.instanceName)).bind fun _ => .done ready

theorem prepare_iff {q : PrivateGenerator.Subject} {table : Table} :
    Runs machine (prepare q) empty table t ↔ q.Ready ⟨table,t⟩ := by
  rw [prepare,require]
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
    · rintro ⟨_,_,items,h,cls,⟨mt,mh⟩,⟨gt,gh⟩,r,c,f,m,g,i,eq⟩
      change table = gt at eq
      subst gt
      exact ⟨items,resolve_back r,Flow.ObjectEffect.normal_iff.mpr
        ⟨(),_,(declaration_iff _ _).mpr c,.read (choose_iff.mpr
          ⟨cls,f,Runs.bind_iff.mpr ⟨mt,mh,install_iff.mpr m,
            Runs.bind_iff.mpr ⟨table,gh,install_iff.mpr g,
              Runs.bind_iff.mpr ⟨(),t,instantiate_iff.mpr i,.done⟩⟩⟩⟩)⟩⟩
  next bad =>
    constructor
    · intro run; cases run
    · exact fun ok => False.elim (bad ((Bool.and_eq_true _ _).mpr ⟨ok.1,ok.2.1⟩))

theorem prepare_exact {q : PrivateGenerator.Subject} {table : Table} :
    Runs machine (prepare q) empty table t ↔ q.start = some ⟨table,t⟩ := by
  rw [prepare_iff]
  constructor
  · rintro ⟨valid,checked,items,h,cls,methods,getters,r,c,f,m,g,i,eq⟩
    have ready : (q.members.valid && q.decl.checked) = true :=
      (Bool.and_eq_true _ _).mpr ⟨valid,checked⟩
    unfold PrivateGenerator.Subject.start
    apply following (show guard _ = (some () : Option Unit) from
      by rw [guard,ite_eq_left ready]; rfl)
    apply following (resolve_back r)
    apply following c
    apply following f
    apply following (installed_back m)
    apply following (installed_back g)
    apply following ((instantiate_exact _ _ _ _).mp (instantiate_iff.mpr i))
    change table = getters.table at eq
    subst table
    rfl
  · exact PrivateGenerator.Subject.ready

end JsProof.Test262.AsyncElementsComposition
