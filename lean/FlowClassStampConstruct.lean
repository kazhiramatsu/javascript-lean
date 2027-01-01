import FlowClassStampBase
import FlowClassStampStage

/-! Derived setup runs on the object returned by the base constructor.
    A thrown value or TypeError leaves the heap at that abrupt step. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.StampFlow
open Values Objects Stamp
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep Operation)

variable {w t : World} {defs : List Stamp.Decl} {q : New}
  {out : Objects.Completion ObjectId}

def continueOn (r : ObjectId) (child : Layer) : Construction :=
  .read fun w =>
    if (lookup r w.routes).isSome && child.fields.any (fun f => !f.hidden) then
      .blocked "public field definition through proxy"
    else (body (layer r child)).bind fun status => .done (status.map fun _ => r)

theorem continue_iff (r : ObjectId) (child : Layer) :
    Implements machine (continueOn r child) (fun w => Stamp.continueOn r w child) := by
  intro w out t
  dsimp only [continueOn,Stamp.continueOn]
  rw [Runs.read_iff]
  split
  · exact Implements.blocked _
  · rw [body_bind]
    constructor
    · rintro ⟨result,h,ran,last⟩
      have done : installLayer r w.heap child = some (result,h) := (layer_iff _ _).mp ran
      cases last
      rw [done]; rfl
    · intro ok
      obtain ⟨⟨_,_⟩,ran,last⟩ := splitBind ok
      cases last
      exact ⟨_,_,(layer_iff _ _).mpr ran,.done⟩

def finish : Option Layer → Objects.Completion ObjectId → Construction
  | some child, .normal r => continueOn r child
  | _, status => .done status

theorem finish_iff (child : Option Layer) (status : Objects.Completion ObjectId) :
    Implements machine (finish child status) (fun w => Stamp.finish child (status,w)) := by
  intro w out t
  cases child with
  | none => exact Implements.done _
  | some child =>
    cases status with
    | normal r => exact continue_iff r child
    | _ => exact Implements.done _

def construct (defs : List Stamp.Decl) (q : New) : Construction :=
  (stage defs q).bind fun p =>
  (baseCall p).bind (finish p.child)

theorem construct_iff :
    Runs machine (construct defs q) w out t ↔ Constructed defs w q (out,t) := by
  rw [construct,Runs.bind_iff]
  constructor
  · rintro ⟨p,_,plan,rest⟩
    obtain ⟨found,rfl⟩ := stage_iff.mp plan
    obtain ⟨_,_,started,last⟩ := Runs.bind_iff.mp rest
    exact .result found ((baseCall_iff _).mp started) ((finish_iff _ _).mp last)
  · intro ok
    cases ok with
    | result found started last =>
      rename_i p base
      obtain ⟨status,u⟩ := base
      exact ⟨p,w,stage_iff.mpr ⟨found,rfl⟩,Runs.bind_iff.mpr
        ⟨status,u,(baseCall_iff _).mpr started,(finish_iff _ _).mpr last⟩⟩

theorem construct_exact (defs : List Stamp.Decl) (q : New) :
    Implements machine (construct defs q) (fun w => Stamp.construct defs w q) := by
  intro w out t
  rw [construct_iff]
  refine ⟨?_,constructed⟩
  intro ok
  cases ok with
  | result staged base last =>
    dsimp only [Stamp.construct]
    rw [staged]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [base]; exact last

theorem super_iff {p : Stamp.Plan} {r : ObjectId} {mid : World} {child : Layer}
    (found : Runs machine (stage defs q) w p w)
    (returned : Runs machine (baseCall p) w (.normal r) mid)
    (derived : p.child = some child) :
    Runs machine (construct defs q) w out t ↔ Runs machine (continueOn r child) mid out t := by
  rw [construct_exact,continue_iff]
  dsimp only
  rw [after_super (stage_iff.mp found).1 ((baseCall_iff _).mp returned) derived]

theorem base_error {p : Stamp.Plan}
    (found : Runs machine (stage defs q) w p w)
    (bad : Runs machine (baseCall p) w .typeError t) :
    Runs machine (construct defs q) w .typeError t :=
  (construct_exact _ _).mpr (type_error_before_child (stage_iff.mp found).1 ((baseCall_iff _).mp bad))

theorem base_throw {p : Stamp.Plan} {e}
    (found : Runs machine (stage defs q) w p w)
    (bad : Runs machine (baseCall p) w (.throwValue e) t) :
    Runs machine (construct defs q) w (.throwValue e) t :=
  (construct_exact _ _).mpr (abrupt_base (stage_iff.mp found).1 ((baseCall_iff _).mp bad))

end JsProof.Test262.Classes.StampFlow
