import FlowClassReturnSetup

/-! Install each class as a pair of ordinary objects. The prototype points
    to its owner, the constructor points to the new prototype, and only
    named classes are entered into the script registry. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ReturnFlow
open Values Objects Derived
open Flow (Runs)
open Flow.Effect (Implements)

def install (name : Option String) (parent : ObjectId)
    (ancestor : Option ObjectId) : Task Installed :=
  .read fun s =>
  (allocate (ctor parent (s.env.h.nodes.length+1))).bind fun owner =>
  (allocate (proto ancestor owner)).bind fun prototype =>
  let cls : Installed := ⟨owner,prototype,[]⟩
  match name with
  | none => .done cls
  | some x =>
    (update fun s => s.withHeap {s.env.h with extra :=
      {s.env.h.extra with classes := (x,cls)::s.env.h.extra.classes}}).bind fun _ =>
        .done cls

theorem install_iff (name parent ancestor) :
    Implements machine (install name parent ancestor) (fun s =>
      let (cls,env) := Derived.install s.env name parent ancestor
      some (cls,{s with env})) := by
  intro s value t
  rw [install,Runs.read_iff,allocate_bind,allocate_bind]
  cases name with
  | none => exact Implements.done _
  | some x =>
    dsimp only
    rw [update_bind]
    exact Implements.done _

def pair (d : Definition) : Task Unit :=
  let first : Task (Option Installed) :=
    match d.parent with
    | none => .done none
    | some p => (install p.name functionPrototype (some objectPrototype)).bind fun c =>
      .done (some c)
  first.bind fun parent =>
    (install (some d.name) ((parent.map Installed.ctor).getD functionPrototype)
      (parent.map Installed.proto)).bind fun child =>
    update fun s => {env := s.env,child,parent}

def ready (d : Definition) (env : Derived.Env) : State :=
  let (base,next) := match d.parent with
    | none => (none,env)
    | some parent =>
      let (c,after) := Derived.install env parent.name functionPrototype (some objectPrototype)
      (some c,after)
  let parent := (base.map Installed.ctor).getD functionPrototype
  let (child,done) := Derived.install next (some d.name) parent (base.map Installed.proto)
  {env := done,child,parent := base}

theorem install_bind {α : Type} {k : Installed → Task α} {name parent ancestor}
    {s t : State} {x : α} :
    Runs machine ((install name parent ancestor).bind k) s x t ↔
      let result := Derived.install s.env name parent ancestor
      Runs machine (k result.1) {s with env := result.2} x t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    have e := (install_iff _ _ _).mp first
    cases e
    exact last
  · exact fun last => ⟨_,_,(install_iff _ _ _).mpr rfl,last⟩

theorem pair_iff {d s t} :
    Runs machine (pair d) s () t ↔ ready d s.env = t := by
  rw [pair,ready]
  cases d.parent with
  | none =>
    dsimp only [Flow.Plan.bind]
    rw [install_bind]
    exact update_iff
  | some p =>
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨_,_,first,last⟩
      rw [install_bind] at first
      cases first
      rw [install_bind] at last
      exact update_iff.mp last
    · intro eq
      exact ⟨_,_,install_bind.mpr .done,install_bind.mpr (update_iff.mpr eq)⟩

def prepare (p : Derived.Program) : Task Unit :=
  (globals p.globals).bind fun _ => pair p.definition

theorem prepare_iff {p t} :
    Runs machine (prepare p) seed () t ↔ Derived.prepare p = some t := by
  rw [prepare,Runs.bind_iff,Derived.prepare]
  constructor
  · rintro ⟨⟨⟩,_,first,last⟩
    obtain ⟨env,ok,rfl⟩ := globals_iff.mp first
    rw [ok]
    exact congrArg some (pair_iff.mp last)
  · intro ok
    obtain ⟨_,first,last⟩ := splitBind ok
    exact ⟨_,_,globals_iff.mpr ⟨_,first,rfl⟩,pair_iff.mpr (Option.some.inj last)⟩

end JsProof.Test262.Classes.ReturnFlow
