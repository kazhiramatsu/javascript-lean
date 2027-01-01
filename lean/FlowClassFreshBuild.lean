import FlowClassFreshInstall

/-!
Link a class, enter a fresh lexical environment, compile its declarations
and initialize its static layer before publishing the class. The enclosing
environment may be shared between two evaluations, the new owner cannot be.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FreshFlow
open Values Objects Fresh
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep)

variable {enter : Handler} {s mid t : World} {parent : Option ClassInfo}
  {outer : Env} {self : Option ObjectId} {shape : Fresh.Shape} {a b : ClassInfo}

def initializeLayer (owner : ObjectId) (part : Layer) : Task Unit :=
  setup (Flow.ObjectEffect.normal (ClassFlow.layer 0 owner part) .done)

theorem initialize_layer {owner : ObjectId} {part : Layer} :
    Runs (system enter) (initializeLayer owner part) s () t ↔
      ∃ h, initLayer (applyCode 0) owner s.heap part = some (.normal (),h) ∧
        {s with heap := h} = t := by
  rw [initializeLayer,setup_iff]
  constructor
  · rintro ⟨_,run,rfl⟩
    obtain ⟨⟨⟩,_,step,last⟩ := Flow.ObjectEffect.normal_iff.mp run
    cases last
    exact ⟨_,(ClassFlow.layer_iff 0 _ _).mp step,rfl⟩
  · rintro ⟨_,step,rfl⟩
    exact ⟨_,Flow.ObjectEffect.normal_iff.mpr
      ⟨(),_,(ClassFlow.layer_iff 0 _ _).mpr step,.done⟩,rfl⟩

def build (parent : Option Installed) (outer : Env) (self : Option ObjectId) (shape : Fresh.Shape) :
    Task ClassInfo :=
  (setup (ClassFlow.connect parent)).bind fun layout =>
  let env := PrivateScope.Scope.mk layout.ctor (names shape.items) :: outer
  let ctx := Context.mk layout.ctor layout.proto env self shape.child
  (items ctx layout shape.items).bind fun done =>
  (initializeLayer layout.ctor done.perClass).bind fun _ =>
  let info : ClassInfo :=
    ⟨⟨layout.ctor,layout.proto,inherited parent ++ [done.perInstance]⟩,env,innerField shape.child⟩
  .read fun w => .write {w with classes := (layout.ctor,info)::w.classes} (.done info)

theorem build_iff (parent : Option Installed) (outer : Env) (self : Option ObjectId)
    (shape : Fresh.Shape) :
    Implements (system enter) (build parent outer self shape)
      (fun w => Fresh.build w parent outer self shape) := by
  intro w out t
  dsimp only [build,Fresh.build]
  rw [setup_bind]
  constructor
  · rintro ⟨layout,h,connected,tail⟩
    obtain ⟨done,next,installed,last⟩ := Runs.bind_iff.mp tail
    obtain ⟨⟨⟩,_,initialized,finish⟩ := Runs.bind_iff.mp last
    obtain ⟨heap,static,rfl⟩ := initialize_layer.mp initialized
    rw [Runs.read_iff,Runs.write_iff] at finish
    cases finish
    have linked : links w.heap parent = some (layout,h) := (ClassFlow.connect_iff _).mp connected
    have placed := (items_iff _ _ _).mp installed
    dsimp only at placed
    rw [linked]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [placed]
    dsimp only [Option.bind_some]
    rw [static]
    rfl
  · intro ok
    obtain ⟨⟨l,h⟩,connected,ok⟩ := splitBind ok
    obtain ⟨⟨done,next⟩,installed,ok⟩ := splitBind ok
    obtain ⟨⟨status,heap⟩,static,ok⟩ := splitBind ok
    cases status with
    | normal d =>
      cases d
      cases ok
      exact ⟨_,_,(ClassFlow.connect_iff _).mpr connected,Runs.bind_iff.mpr
        ⟨_,_,(items_iff _ _ _).mpr installed,Runs.bind_iff.mpr
          ⟨(),_,initialize_layer.mpr ⟨_,static,rfl⟩,.read (.write .done)⟩⟩⟩
    | _ => cases ok

def evaluate (parent : Option ClassInfo) (outer : Env) (self : Option ObjectId) (shape : Fresh.Shape) :
    Task ClassInfo :=
  if parent.all fun cls => cls.field.isNone then
    (build (parent.map ClassInfo.cls) outer self shape).bind fun info =>
      .read fun next =>
      if info.cls.ctor < next.heap.nodes.length then .done info
      else .blocked "constructor is not live"
  else .blocked "unsupported parent field"

theorem evaluate_iff (parent : Option ClassInfo) (outer : Env) (self : Option ObjectId)
    (shape : Fresh.Shape) :
    Implements (system enter) (evaluate parent outer self shape)
      (fun w => Fresh.evaluate w parent outer self shape) := by
  intro w out t
  dsimp only [evaluate,Fresh.evaluate,guard]
  cases parent.all (fun cls => cls.field.isNone) with
  | false => exact Implements.blocked _
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl]
    dsimp only [pure,Option.bind_eq_bind,Option.bind_some]
    rw [following (build_iff _ _ _ _)]
    cases Fresh.build w (parent.map ClassInfo.cls) outer self shape with
    | none => exact ⟨False.elim,fun bad => by cases bad⟩
    | some pair =>
      obtain ⟨info,next⟩ := pair
      dsimp only [Option.bind_some]
      rw [Runs.read_iff]
      split
      · exact Implements.done _
      · exact Implements.blocked _

theorem reevaluation (first : Runs (system enter) (evaluate parent outer self shape) s a mid)
    (second : Runs (system enter) (evaluate parent outer self shape) mid b t) :
    a.cls.ctor < b.cls.ctor ∧ a.env = ⟨a.cls.ctor,names shape.items⟩ :: outer ∧
      b.env = ⟨b.cls.ctor,names shape.items⟩ :: outer :=
  reevaluated ((evaluate_iff _ _ _ _).mp first) ((evaluate_iff _ _ _ _).mp second)

end JsProof.Test262.Classes.FreshFlow
