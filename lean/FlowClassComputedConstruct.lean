import FlowClassComputedNames

/-!
Only after all keys have been evaluated do classes register themselves
and initialize statics. Optional instance creation follows statics.
Object literal fields were installed immediately during collection.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ComputedFlow
open Values Objects WithComputed
open Flow (Plan Runs)
open ClassFlow (Dispatch Reply ProgramStep)

def initial (g : Global) : State := ⟨g,Classes.empty⟩

def beginHeap : Subject → ProgramStep Queue
  | .object _ => (ClassFlow.allocate none).bind fun o =>
    .done {ctor := o,proto := o,object := true}
  | .classType .. => (ClassFlow.connect none).bind fun l =>
    .done {ctor := l.ctor,proto := l.proto,object := false}

def create (subject : Subject) : ScriptStep Queue := onHeap (beginHeap subject)

theorem create_iff {subject : Subject} {g : Global} {q : Queue} {s : State} :
    Runs machine (create subject) (initial g) q s ↔
      start g subject = some (q.stage s) := by
  rw [create,on_heap]
  cases subject with
  | object =>
    rw [beginHeap,ClassFlow.allocate,ClassFlow.allocate_step,Runs.done_iff]
    constructor
    · rintro ⟨⟨rfl,heap⟩,global⟩
      let a := Classes.empty.allocate {}
      exact congrArg some ((stage_eq (q := ⟨a.1,a.1,true,[],[]⟩)).mpr
        ⟨rfl,State.mk.injEq .. |>.mpr ⟨global,heap⟩⟩)
    · intro ok
      let a := Classes.empty.allocate {}
      have eq : Queue.stage {ctor := a.1,proto := a.1,object := true} ⟨g,a.2⟩ = q.stage s :=
        Option.some.inj ok
      obtain ⟨rfl,rfl⟩ := stage_eq.mp eq
      exact ⟨⟨rfl,rfl⟩,rfl⟩
  | classType name localVar decl =>
    rw [beginHeap,Runs.bind_iff,start]
    constructor
    · rintro ⟨⟨l,h,init,done⟩,same⟩
      obtain ⟨rfl,eq⟩ := Runs.done_iff.mp done
      have link : links Classes.empty none = some (l,h) := (ClassFlow.connect_iff none).mp init
      rw [link]
      exact congrArg some ((stage_eq (q := ⟨l.ctor,l.proto,false,[],[]⟩)).mpr
        ⟨rfl,State.mk.injEq .. |>.mpr ⟨same,eq⟩⟩)
    · cases link : links Classes.empty none with
      | none => intro bad; cases bad
      | some pair =>
        obtain ⟨l,h⟩ := pair
        intro ok
        have eq : Queue.stage {ctor := l.ctor,proto := l.proto,object := false} ⟨g,h⟩ =
            q.stage s := Option.some.inj ok
        obtain ⟨rfl,rfl⟩ := stage_eq.mp eq
        exact ⟨⟨l,h,(ClassFlow.connect_iff none).mpr link,.done⟩,rfl⟩

def localName (name : String) (i : ObjectId) (h : Store) : Store :=
  {h with extra := {h.extra with locals := (name,i)::h.extra.locals}}

def remember (name : String) (i : ObjectId) : ProgramStep Unit :=
  .read fun h => .write (localName name i h) (.done ())

def construct (name localVar : String) (q : Queue) : ProgramStep Unit :=
  Flow.ObjectEffect.normal (ClassFlow.make 1 name) fun i =>
    (install q.ctor i q.instances).bind fun _ => remember localVar i

def endHeap (q : Queue) : Subject → ProgramStep Unit
  | .object name => remember name q.ctor
  | .classType name receiver _ =>
    .read fun h => .write ((q.stage ⟨.empty,h⟩).register name)
      ((install q.ctor q.ctor q.statics).bind fun _ =>
        match receiver with
        | none => .done ()
        | some localVar => construct name localVar q)

theorem remember_iff {name : String} {i : ObjectId} {h t : Store} :
    Runs ClassFlow.machine (remember name i) h () t ↔ localName name i h = t := by
  rw [remember,Runs.read_iff,Runs.write_iff,Runs.done_iff,and_iff_right rfl]

theorem finish_heap {q : Queue} {s : State} {subject : Subject} {h : Store} :
    Runs ClassFlow.machine (endHeap q subject) s.heap () h ↔
      (q.stage s).finish subject = some h := by
  cases subject with
  | object name => exact remember_iff.trans (Option.some.injEq _ _).symm.to_iff
  | classType name receiver decl =>
    dsimp only [endHeap]
    rw [Runs.read_iff,Runs.write_iff,Runs.bind_iff]
    cases receiver with
    | none =>
      constructor
      · rintro ⟨_,_,first,done⟩
        obtain ⟨_,rfl⟩ := Runs.done_iff.mp done
        exact install_iff.mp first
      · exact fun ok => ⟨(),h,install_iff.mpr ok,.done⟩
    | some localVar =>
      rw [Stage.finish]
      constructor
      · rintro ⟨_,u,first,more⟩
        have init : fields (q.stage s).ctor (q.stage s).ctor ((q.stage s).register name)
            (q.stage s).statics = some u := install_iff.mp first
        dsimp only [construct] at more
        rw [Flow.ObjectEffect.normal_iff] at more
        obtain ⟨i,t,made,rest⟩ := more
        obtain ⟨_,z,body,last⟩ := Runs.bind_iff.mp rest
        have result : Classes.construct (applyCode 1) u name = some (.normal i,t) :=
          (ClassFlow.make_iff _ _).mp made
        have run : fields (q.stage s).ctor i t (q.stage s).instances = some z :=
          install_iff.mp body
        rw [init]
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [result]
        dsimp only [Option.bind_some]
        rw [run]
        exact congrArg some (remember_iff.mp last)
      · cases init : fields (q.stage s).ctor (q.stage s).ctor ((q.stage s).register name)
          (q.stage s).statics with
        | none => intro bad; cases bad
        | some u =>
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          cases made : Classes.construct (applyCode 1) u name with
          | none => intro bad; cases bad
          | some pair =>
            obtain ⟨c,t⟩ := pair
            cases c with
            | typeError | throwValue => intro bad; cases bad
            | normal i =>
              dsimp only [Option.bind_some]
              cases run : fields (q.stage s).ctor i t (q.stage s).instances with
              | none => intro bad; cases bad
              | some final =>
                intro ok
                refine ⟨(),u,install_iff.mpr init,?_⟩
                dsimp only [construct]
                rw [Flow.ObjectEffect.normal_iff]
                exact ⟨i,t,(ClassFlow.make_iff _ _).mpr made,Runs.bind_iff.mpr
                  ⟨(),final,install_iff.mpr run,remember_iff.mpr (Option.some.inj ok)⟩⟩

def finish (q : Queue) (subject : Subject) : ScriptStep Unit := onHeap (endHeap q subject)

theorem finish_iff {q : Queue} {subject : Subject} {s t : State} :
    Runs machine (finish q subject) s () t ↔
      (q.stage s).finish subject = some t.heap ∧ s.global = t.global := by
  rw [finish,on_heap,finish_heap]

end JsProof.Test262.Classes.ComputedFlow
