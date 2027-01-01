import FlowClassStampWorld
import Test262ClassStampConstruct

/-! Resolve the class and its declaration before choosing the forwarding
    convention. This profile covers only a base and one derived layer. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.StampFlow
open Values Objects Stamp
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep Operation)

def argument (q : New) (w : World) : Option (Option ObjectId) :=
  match q.argument with
  | none => some none
  | some x => (lookup x w.heap.extra.locals).map some

def forwarded (ctor : Ctor) (arg : Option ObjectId) : Option (Option ObjectId) :=
  match ctor with
  | .implicit | .forward true => some arg
  | .forward false => some none
  | _ => none

def plan (defs : List Stamp.Decl) (cls : Installed) (d : Stamp.Decl) (arg : Option ObjectId) :
    Task Stamp.Plan :=
  match cls.layers,d.spec.parent with
  | [base],none => .done ⟨cls.proto,d.ctor,base,none,arg⟩
  | [base,child],some parent =>
    fetch (fun _ => defs.find? (fun decl => decl.spec.name == parent)) fun prior =>
    fetch (fun _ => forwarded d.ctor arg) fun given =>
    .done ⟨cls.proto,prior.ctor,base,some child,given⟩
  | _,_ => .blocked "unavailable constructor layer"

def stage (defs : List Stamp.Decl) (q : New) : Task Stamp.Plan :=
  fetch (fun w => lookup q.target w.heap.extra.classes) fun cls =>
  fetch (fun _ => defs.find? (fun decl => decl.spec.name == q.target)) fun d =>
  fetch (argument q) fun arg => plan defs cls d arg

private theorem fetched {α : Type} {f : World → Option α} {k : α → Task Stamp.Plan}
    {g : α → Option Stamp.Plan} {w t : World} {p : Stamp.Plan}
    (rest : ∀ a, Runs machine (k a) w p t ↔ g a = some p ∧ w = t) :
    Runs machine (fetch f k) w p t ↔ (f w).bind g = some p ∧ w = t := by
  rw [fetch_iff]
  constructor
  · rintro ⟨a,found,ok⟩
    rw [found]
    exact (rest _).mp ok
  · rintro ⟨ok,rfl⟩
    obtain ⟨_,found,last⟩ := splitBind ok
    exact ⟨_,found,(rest _).mpr ⟨last,rfl⟩⟩

private theorem unavailable {msg : String} {w t : World} {p : Stamp.Plan} :
    Runs machine (.blocked msg) w p t ↔ (none : Option Stamp.Plan) = some p ∧ w = t :=
  ⟨fun bad => (by cases bad),fun ⟨bad,_⟩ => by cases bad⟩

private theorem ready {w t : World} {p result : Stamp.Plan} :
    Runs machine (.done result) w p t ↔ some result = some p ∧ w = t :=
  ⟨fun ran => by cases ran; exact ⟨rfl,rfl⟩,fun ⟨ok,rfl⟩ => by cases ok; exact .done⟩

theorem stage_iff {w t : World} {p : Stamp.Plan} {defs : List Stamp.Decl} {q : New} :
    Runs machine (stage defs q) w p t ↔ staged w defs q = some p ∧ w = t := by
  rw [stage,staged]
  refine fetched ?_
  intro cls
  refine fetched ?_
  intro d
  unfold argument
  cases q.argument <;> refine fetched ?_ <;> intro arg
  all_goals
    dsimp only [plan]
    rcases cls.layers with _ | ⟨base, _ | ⟨child, _ | rest⟩⟩
    all_goals
      cases d.spec.parent
      all_goals
        first
        | exact unavailable
        | exact ready
        | refine fetched ?_
          intro prior
          unfold forwarded
          cases d.ctor
          case' forward flag => cases flag
          all_goals
            refine fetched ?_
            intro given
            exact ready

end JsProof.Test262.Classes.StampFlow
