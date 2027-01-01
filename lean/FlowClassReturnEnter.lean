import FlowClassReturnSuper

/-! The optional closure captures this activation. A stored closure
    is installed on the iterator object before the body executes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ReturnFlow
open Values Objects Derived
open Flow (Runs)
open Flow.Effect (Implements)

def enter (c : Derived.Constructor) : Task Unit :=
  (record .enter).bind fun _ =>
  match c.arrow with
  | none => .done ()
  | some alias =>
    (allocate {prototype := some functionPrototype}).bind fun id =>
    (update (fun s => {s with arrow := some (alias,id)})).bind fun _ =>
    match alias with
    | .variable _ => .done ()
    | .property dest key =>
      if key != "next" && key != "return" then
        fetch (fun s => s.variable dest) fun
        | .iterator holder _ => define holder key (.object id)
        | _ => .blocked "missing arrow destination"
      else .blocked "reserved iterator method"

theorem enter_iff {c : Derived.Constructor} {s t : State} :
    Runs machine (enter c) s () t ↔ Derived.enter c s = some t := by
  rw [enter.eq_def,record,update_bind,Derived.enter.eq_def]
  cases c.arrow with
  | none => exact ⟨fun ran => by cases ran; rfl,fun eq => by cases eq; exact .done⟩
  | some alias =>
    dsimp only
    rw [allocate_bind,update_bind]
    cases alias with
    | «variable» => exact ⟨fun ran => by cases ran; rfl,fun eq => by cases eq; exact .done⟩
    | property dest key =>
      dsimp only [guard,State.variable,State.note,State.withHeap]
      split
      · rw [fetch,Runs.read_iff]
        dsimp only [Option.bind_eq_bind,pure,Option.bind_some]
        cases lookup dest s.env.vars with
        | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
        | some cell =>
          cases cell with
          | iterator =>
            dsimp only
            rw [define_iff]
            constructor
            · rintro ⟨h,set,rfl⟩
              dsimp only at set
              rw [set]; rfl
            · intro ok
              obtain ⟨h,set,last⟩ := splitBind ok
              cases last
              exact ⟨_,set,rfl⟩
          | _ => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
      · exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩

end JsProof.Test262.Classes.ReturnFlow
