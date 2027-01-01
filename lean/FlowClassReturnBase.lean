import FlowClassReturnState

/-! The base runs with the derived prototype. Its writes commit before
    BindThisValue checks the state of the current receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ReturnFlow
open Values Objects Derived
open Flow (Runs)
open Flow.Effect (Implements)

def baseWrite (id : ObjectId) : Option Nat → Task Unit
  | none => .done ()
  | some n => (define id "prop" (numeric n)).bind fun _ => record (.writeProp n)

def baseCount : Option String → Task Unit
  | none => .done ()
  | some name => (increment name).bind fun _ => .done ()

def baseEffect (p : Parent) (id : ObjectId) : Task Unit :=
  (update (fun s => if p.name.isSome then s.note .base else s)).bind fun _ =>
  (baseWrite id p.writes).bind fun _ =>
  baseCount p.increments

variable {sys : Flow.System State Parent ObjectId} {s t : State} {id : ObjectId} {p : Parent}

private def bumped (s : State) : Option String → Option State
  | none => some s
  | some name => do return (← s.increment name).2

private theorem count_iff {name : Option String} :
    Runs sys (baseCount name) s () t ↔ bumped s name = some t := by
  cases name with
  | none => exact ⟨fun ran => by cases ran; rfl,fun eq => by cases eq; exact .done⟩
  | some name =>
    rw [baseCount,Runs.bind_iff,bumped]
    constructor
    · rintro ⟨_,_,first,last⟩
      cases last
      have ok : s.increment name = some (_,t) := (increment_iff _).mp first
      rw [ok]; rfl
    · intro ok
      obtain ⟨⟨_,_⟩,first,last⟩ := splitBind ok
      cases last
      exact ⟨_,_,(increment_iff _).mpr first,.done⟩

private def wrote (s : State) (id : ObjectId) : Option Nat → Option State
  | none => some s
  | some n => do
    let h ← Classes.define s.env.h id "prop" (.fresh (numeric n))
    return (s.withHeap h).note (.writeProp n)

private theorem write_iff {n : Option Nat} :
    Runs sys (baseWrite id n) s () t ↔ wrote s id n = some t := by
  cases n with
  | none => exact ⟨fun ran => by cases ran; rfl,fun eq => by cases eq; exact .done⟩
  | some n =>
    rw [baseWrite,Runs.bind_iff,wrote]
    constructor
    · rintro ⟨⟨⟩,_,start,last⟩
      obtain ⟨_,created,rfl⟩ := define_iff.mp start
      rw [created]
      cases update_iff.mp last
      rfl
    · intro ok
      obtain ⟨_,created,last⟩ := splitBind ok
      cases last
      exact ⟨(),_,define_iff.mpr ⟨_,created,rfl⟩,update_iff.mpr rfl⟩

theorem baseEffect_iff :
    Runs sys (baseEffect p id) s () t ↔ Derived.baseEffect p id s = some t := by
  let initial := if p.name.isSome then s.note .base else s
  have stage : Derived.baseEffect p id s =
      (wrote initial id p.writes).bind (fun mid => bumped mid p.increments) := by
    unfold Derived.baseEffect
    cases p.writes with
    | none => cases p.increments <;> rfl
    | some n =>
      dsimp only [wrote,initial]
      cases Classes.define (if p.name.isSome then s.note .base else s).env.h id "prop"
        (.fresh (numeric n)) <;> cases p.increments <;> rfl
  rw [baseEffect,update_bind,Runs.bind_iff,stage]
  constructor
  · rintro ⟨⟨⟩,_,write,count⟩
    have early : wrote initial id p.writes = some _ := write_iff.mp write
    rw [early]
    exact count_iff.mp count
  · intro ok
    obtain ⟨_,first,last⟩ := splitBind ok
    exact ⟨(),_,write_iff.mpr first,count_iff.mpr last⟩

def base (p : Parent) : Task ObjectId :=
  .read fun s =>
  (allocate {prototype := some s.child.proto}).bind fun receiver =>
  (baseEffect p receiver).bind fun _ => .done receiver

theorem base_iff (p : Parent) :
    Implements sys (base p) (runBase p) := by
  intro s id t
  rw [base,Runs.read_iff,allocate_bind,Runs.bind_iff,runBase]
  dsimp only
  constructor
  · rintro ⟨⟨⟩,_,run,last⟩
    cases last
    rw [baseEffect_iff.mp run]; rfl
  · intro ok
    obtain ⟨_,run,last⟩ := splitBind ok
    cases last
    exact ⟨(),_,baseEffect_iff.mpr run,.done⟩

abbrev machine := Flow.plain base

def request (p : Parent) : Task ObjectId := .request p .done

theorem request_iff (p : Parent) :
    Implements machine (request p) (runBase p) := by
  intro s id t
  rw [request,Runs.request_iff]
  constructor
  · rintro ⟨_,_,_,run,last⟩
    cases last
    exact (base_iff _).mp run
  · exact fun ok => ⟨trivial,_,_,(base_iff _).mpr ok,.done⟩

end JsProof.Test262.Classes.ReturnFlow
