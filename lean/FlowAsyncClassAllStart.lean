import FlowAsyncClassAllReact

/-! Both clients receive the table from the same class instance.
    Field assertions and the pre-call setup are subprograms of the
    class machine and leave their exact post-effect heaps behind. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncClassAllComposition
open Values Classes
open Classes.PrivateGenerator (Table)
open AsyncClassAll (Flavor Argument Work Batch Ledger Machine)
open Flow (Runs)

open Classes.ClassFlow
open AsyncElementsComposition (observe before before_iff following)
open AsyncElements (bindSome)
variable {m : System} {s : Machine} {p : AsyncClassAll.Program}

def initial : Machine := ⟨{heap := empty},none⟩

def embedded {A : Type} (op : ProgramStep A) : Code A :=
  active.lift id (classes.lift id op)

def store (s : Machine) (h : Store) : Machine :=
  {s with active := {s.active with heap := h}}

theorem embedded_iff (fit : active.Fits batchVM m) {A : Type}
    {op : ProgramStep A} {a : A} {t : Machine} :
    Runs m (embedded op) s a t ↔
      ∃ h, Runs machine op s.active.heap a h ∧ t = store s h := by
  constructor
  · intro run
    obtain ⟨_,_,sub,rfl,rfl⟩ := (fit.iff id).mp run
    obtain ⟨_,h,act,rfl,rfl⟩ := (class_fits.iff id).mp sub
    exact ⟨h,act,rfl⟩
  · rintro ⟨h,act,rfl⟩
    exact fit.forward id (class_fits.forward id act rfl) rfl

def openClient (p : AsyncClassAll.Program) (table : Table) : Code Unit :=
  match p.observer with
  | .direct checks =>
    (embedded (AsyncElementsComposition.collect (observe true []) checks)).bind fun _ =>
      (active.lift id (begin p.kind table p.requests)).bind fun _ =>
        .read fun s => .write {s with outside := none} (.done ())
  | .nested e expected =>
    (embedded (before e)).bind fun r => react p table e.generator expected r

theorem initialize_exact (fit : active.Fits batchVM m) (table : Table) :
    Done m (openClient p table) s (p.initialize ⟨table,s.active.heap⟩) := by
  intro t
  rw [openClient,AsyncClassAll.Program.initialize]
  cases p.observer with
  | direct checks =>
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨events,u,step,rest⟩
      obtain ⟨h,act,rfl⟩ := (embedded_iff fit).mp step
      obtain ⟨⟨⟩,_,calls,done⟩ := Runs.bind_iff.mp rest
      obtain ⟨⟨⟩,child,begun,_,rfl⟩ := (fit.iff id).mp calls
      cases Runs.write_iff.mp (Runs.read_iff.mp done)
      apply following ((AsyncElementsComposition.collect_exact _ _).mp act)
      exact following ((begin_exact _ _ _).mp begun) rfl
    · intro ok
      obtain ⟨⟨events,h⟩,ran,ok⟩ := bindSome ok
      obtain ⟨b,sent,ok⟩ := bindSome ok
      cases ok
      exact ⟨events,store s h,(embedded_iff fit).mpr ⟨_,(AsyncElementsComposition.collect_exact _ _).mpr ran,rfl⟩,
        Runs.bind_iff.mpr ⟨(),_,fit.forward id ((begin_exact _ _ _).mpr sent) rfl,
          .read (.write .done)⟩⟩
  | nested e expected =>
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨r,u,step,rest⟩
      obtain ⟨h,act,rfl⟩ := (embedded_iff fit).mp step
      obtain ⟨seen,restored,setup,recovery,call,rfl⟩ := before_iff.mp act
      apply following setup
      apply following recovery
      apply following ((AsyncElements.Entry.enter_iff _ _ _ _).mpr call)
      exact (react_exact fit _ _ _ _).mp rest
    · intro ok
      obtain ⟨seen,setup,ok⟩ := bindSome ok
      obtain ⟨restored,recovery,ok⟩ := bindSome ok
      obtain ⟨r,call,ok⟩ := bindSome ok
      exact ⟨r,store s r.now,(embedded_iff fit).mpr ⟨r.now,before_iff.mpr
        ⟨seen,restored,setup,recovery,(AsyncElements.Entry.enter_iff _ _ _ _).mp call,rfl⟩,rfl⟩,
        (react_exact fit _ _ _ _).mpr ok⟩

def start (p : AsyncClassAll.Program) : Code Unit :=
  (embedded (layout p.kind p.subject)).bind (openClient p)

theorem start_exact (fit : active.Fits batchVM m) : Done m (start p) initial p.start := by
  intro t
  rw [start,Runs.bind_iff,AsyncClassAll.Program.start]
  constructor
  · rintro ⟨table,u,step,more⟩
    obtain ⟨h,build,rfl⟩ := (embedded_iff fit).mp step
    apply following (layout_exact.mp build)
    exact (initialize_exact fit _).mp more
  · intro ok
    obtain ⟨⟨table,h⟩,build,launch⟩ := bindSome ok
    exact ⟨table,store initial h,(embedded_iff fit).mpr ⟨h,layout_exact.mpr build,rfl⟩,
      (initialize_exact fit _).mpr launch⟩

end JsProof.Test262.AsyncClassAllComposition
