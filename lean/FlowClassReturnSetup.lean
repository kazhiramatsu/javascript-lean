import FlowClassReturnBase

/-! Populate globals. The initial frame is a machine state even before the
    child class has been installed. During this phase no code may call it. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ReturnFlow
open Values Objects Derived
open Flow (Runs)
open Flow.Effect (Implements)

def frame (env : Derived.Env) : State :=
  {env, child := ⟨objectConstructor,objectPrototype,[]⟩, parent := none}

def seed : State := frame intrinsic

def register (name : String) (value : Cell) : Task Unit :=
  update fun s => s.write name value

def addFrom (env : Derived.Env) (g : Derived.Global) : Task Unit :=
    if (lookup g.name env.vars).isNone then
      match g.initial with
      | .counter => register g.name (.counter 0)
      | .uninitialized => register g.name (.value .undef)
      | .error =>
        match throwHarness env.h [] with
        | (.throwValue v,h) =>
          (update (fun s => s.withHeap h)).bind fun _ => register g.name (.error v)
        | _ => .blocked "expected harness exception"
      | .iterator close =>
        (allocate {prototype := some objectPrototype}).bind fun id =>
          register g.name (.iterator id close)
    else .blocked "name already bound"

def add (g : Derived.Global) : Task Unit := .read fun s => addFrom s.env g

variable {env : Derived.Env} {g : Derived.Global} {t : State}

theorem add_iff :
    Runs machine (add g) (frame env) () t ↔
      ∃ next, env.add g = some next ∧ frame next = t := by
  rw [add,Runs.read_iff,Env.add]
  change Runs machine (addFrom env g) _ _ _ ↔ _
  dsimp only [guard,addFrom]
  by_cases fresh : (lookup g.name env.vars).isNone = true
  · rw [ite_eq_left fresh,ite_eq_left fresh]
    dsimp only [Pure.pure,Bind.bind,Option.bind]
    cases g.initial with
    | error =>
      dsimp only
      rcases throwHarness env.h [] with ⟨result,h⟩
      cases result with
      | throwValue =>
        dsimp only
        rw [update_bind,register,update_iff]
        exact ⟨fun eq => ⟨_,rfl,eq⟩,fun ⟨_,ok,eq⟩ => by cases ok; exact eq⟩
      | _ => exact ⟨fun bad => (by cases bad),fun ⟨_,bad,_⟩ => by cases bad⟩
    | iterator =>
      dsimp only
      rw [allocate_bind,register,update_iff]
      exact ⟨fun eq => ⟨_,rfl,eq⟩,fun ⟨_,ok,eq⟩ => by cases ok; exact eq⟩
    | counter | uninitialized =>
      dsimp only
      rw [register,update_iff]
      exact ⟨fun eq => ⟨_,rfl,eq⟩,fun ⟨_,ok,eq⟩ => by cases ok; exact eq⟩
  · rw [ite_eq_right fresh,ite_eq_right fresh]
    exact ⟨fun bad => (by cases bad),fun ⟨_,bad,_⟩ => by cases bad⟩

def globals : List Derived.Global → Task Unit
  | [] => .done ()
  | g::gs => (add g).bind fun _ => globals gs

theorem globals_iff {gs : List Derived.Global} :
    Runs machine (globals gs) (frame env) () t ↔
      ∃ next, env.initialize gs = some next ∧ frame next = t := by
  induction gs generalizing env with
  | nil =>
    exact ⟨fun ran => by cases ran; exact ⟨_,rfl,rfl⟩,
      fun ⟨_,eq,h⟩ => by cases eq; cases h; exact .done⟩
  | cons g gs ih =>
    rw [globals,Runs.bind_iff,Env.initialize]
    constructor
    · rintro ⟨⟨⟩,_,first,more⟩
      obtain ⟨mid,one,rfl⟩ := add_iff.mp first
      obtain ⟨last,success,eq⟩ := ih.mp more
      rw [one]
      exact ⟨last,success,eq⟩
    · rintro ⟨_,ok,eq⟩
      obtain ⟨_,one,two⟩ := splitBind ok
      exact ⟨(),_,add_iff.mpr ⟨_,one,rfl⟩,ih.mpr ⟨_,two,eq⟩⟩

end JsProof.Test262.Classes.ReturnFlow
