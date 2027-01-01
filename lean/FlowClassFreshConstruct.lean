import FlowClassFreshBuild

/-!
Initialize the shared private methods and per-instance fields before
evaluating a nested class expression. Extending the outer constructor
and capturing its receiver are independent choices.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FreshFlow
open Values Objects Fresh
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep)

variable {enter : Handler} {s t : World} {cls : ClassInfo} {id : ObjectId}

def classParent (d : Definition) (w : World) : Option (Option ClassInfo) :=
  match d.parent with
  | none => some none
  | some key => (w.classInfo key).map some

private theorem definition_start (d : Definition) (w : World) :
    d.start w = (do
      let parent ← classParent d w
      let (cls,next) ← Fresh.evaluate w parent [] none d.shape
      return next.bind d.name (.object cls.cls.ctor)) := by
  rw [Definition.start,classParent]
  cases d.parent <;> rfl

def definition (d : Definition) : Task Unit :=
  fetch (classParent d) fun parent =>
  (evaluate parent [] none d.shape).bind fun info =>
    .read fun w => .write (w.bind d.name (.object info.cls.ctor)) (.done ())

theorem definition_iff {d : Definition} :
    Runs (system enter) (definition d) s () t ↔ d.start s = some t := by
  rw [definition,fetch_iff,definition_start]
  constructor
  · rintro ⟨parent,base,run⟩
    obtain ⟨info,next,created,last⟩ := Runs.bind_iff.mp run
    rw [Runs.read_iff,Runs.write_iff] at last
    cases last
    have ok : Fresh.evaluate s parent [] none d.shape = some (info,next) :=
      (evaluate_iff _ _ _ _).mp created
    rw [base]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ok]; rfl
  · intro ok
    obtain ⟨parent,base,ok⟩ := splitBind ok
    obtain ⟨⟨info,next⟩,created,ok⟩ := splitBind ok
    cases ok
    exact ⟨_,base,Runs.bind_iff.mpr ⟨_,_,(evaluate_iff _ _ _ _).mpr created,.read (.write .done)⟩⟩

def inner (env : Env) (owner receiver : ObjectId) (c : Inner) : Task ClassInfo :=
  fetch (fun w => parentOf w owner c) fun parent =>
  evaluate parent env (if c.capture then some receiver else none) ⟨c.items,none⟩

theorem inner_iff (env : Env) (owner receiver : ObjectId) (c : Inner) :
    Implements (system enter) (inner env owner receiver c)
      (fun w => innerClass w env owner receiver c) := by
  intro w out u
  rw [inner,fetch_iff]
  dsimp only [innerClass]
  constructor
  · rintro ⟨parent,found,run⟩
    rw [found]
    exact (evaluate_iff _ _ _ _).mp run
  · intro ok
    obtain ⟨_,found,ran⟩ := splitBind ok
    exact ⟨_,found,(evaluate_iff _ _ _ _).mpr ran⟩

def child (cls : ClassInfo) (id : ObjectId) : Task Unit :=
  match cls.field with
  | none => .done ()
  | some c =>
    (inner cls.env cls.cls.ctor id c).bind fun info =>
      defineProperty id c.key (.fresh (.object info.cls.ctor)) ()

theorem child_iff :
    Runs (system enter) (child cls id) s () t ↔ defineChild s cls id = some t := by
  rw [child,defineChild]
  cases cls.field with
  | none =>
    rw [Runs.done_iff,and_iff_right rfl]
    exact ⟨fun e => congrArg some e,Option.some.inj⟩
  | some c =>
    dsimp only
    rw [following (inner_iff _ _ _ _)]
    cases innerClass s cls.env cls.cls.ctor id c with
    | none => exact ⟨False.elim,fun bad => by cases bad⟩
    | some pair =>
      obtain ⟨info,next⟩ := pair
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [define_iff]
      dsimp only
      cases define next.heap id c.key (.fresh (.object info.cls.ctor)) with
      | none => constructor <;> intro bad <;> cases bad
      | some => constructor <;> intro ok <;> cases ok <;> rfl

def create (cls : ClassInfo) : Task ObjectId :=
  (setup (Flow.ObjectEffect.normal (ClassFlow.instanceOf 0 cls.cls) .done)).bind fun id =>
  (child cls id).bind fun _ => .done id

theorem create_spec :
    Runs (system enter) (create cls) s id t ↔ Created s cls id t := by
  rw [create,setup_bind]
  constructor
  · rintro ⟨r,h,start,rest⟩
    obtain ⟨_,_,ran,last⟩ := Flow.ObjectEffect.normal_iff.mp start
    cases last
    obtain ⟨⟨⟩,_,installed,done⟩ := Runs.bind_iff.mp rest
    cases done
    rw [ClassFlow.instance_iff] at ran
    dsimp only at ran
    let allocated := s.heap.allocate {prototype := some cls.cls.proto}
    cases called : initializeAll (applyCode 0) allocated.1 allocated.2 cls.cls.layers with
    | none =>
      rw [show initializeAll (applyCode 0) _ _ _ = none from called] at ran
      cases ran
    | some pair =>
      obtain ⟨out,u⟩ := pair
      rw [called] at ran
      cases out <;> cases ran
      exact ⟨rfl,_,called,child_iff.mp installed⟩
  · rintro ⟨rfl,h,initialized,field⟩
    refine ⟨_,h,Flow.ObjectEffect.normal_iff.mpr
      ⟨_,_,?_,.done⟩,Runs.bind_iff.mpr ⟨(),_,child_iff.mpr field,.done⟩⟩
    rw [ClassFlow.instance_iff]
    dsimp only
    rw [initialized]
    rfl

theorem create_iff (cls : ClassInfo) :
    Implements (system enter) (create cls) (fun w => Fresh.create w cls) := by
  intro w r u
  rw [create_spec]
  refine ⟨?_,created⟩
  rintro ⟨rfl,_,init,child⟩
  dsimp only [Fresh.create]
  rw [init]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [child]
  rfl

end JsProof.Test262.Classes.FreshFlow
