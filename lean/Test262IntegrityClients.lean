import ObjectIntegrityOrdinary
import Test262AssignRealm
import Test262EditRealm

/-! The earlier Object.assign and array editing fragments use bulk
descriptor transformations. Both agree with ordinary SetIntegrityLevel. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.IntegrityClients

open Objects Objects.Integrity

def asAssignment : Level → Assignments.Integrity
  | .sealed => .seal
  | .frozen => .freeze

theorem assignment_descriptor (level : Level) (d : Descriptor) :
    (asAssignment level).apply d = restrict level d := by
  cases level <;> cases d <;> rfl

theorem edit_descriptor (d : Descriptor) :
    EditScripts.frozen d = restrict .frozen d := by cases d <;> rfl

private theorem mapped (f : Descriptor → Descriptor) (level : Level)
    (same : ∀ d, f d = restrict level d) (props : List (Key × Descriptor)) :
    props.map (fun (k,d) => (k,f d)) = props.map (fun (k,d) => (k,restrict level d)) := by
  induction props with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨k,d⟩ := item
    dsimp only [List.map]
    rw [same,ih]

theorem secure_eq (level : Level) (o : Object) :
    Assignments.secure (asAssignment level) o = protect level o := by
  rw [Assignments.secure,protect,mapped _ level (assignment_descriptor level)]

theorem freeze_eq (o : Object) : EditScripts.freeze o = protect .frozen o := by
  rw [EditScripts.freeze,protect,mapped _ .frozen edit_descriptor]

theorem secure_iff {o t : Object} (uniq : o.Unique) (level : Level) :
    t = Assignments.secure (asAssignment level) o ↔ Ordinary level o t := by
  rw [secure_eq,ordinary_iff uniq]

theorem freeze_iff {o t : Object} (uniq : o.Unique) :
    t = EditScripts.freeze o ↔ Ordinary .frozen o t := by
  rw [freeze_eq,ordinary_iff uniq]

theorem secure_run {S : Type} {h : Heap S} {i : ObjectId} {o : Object}
    (hit : h.node i = some o) (uniq : o.Unique) (level : Level) :
    Runs ordinary h i (.set level) (.normal true,h.setNode i (Assignments.secure (asAssignment level) o)) := by
  rw [secure_eq,←run_iff,run_set hit uniq]

theorem freeze_test (o : Object) : test .frozen (EditScripts.freeze o) = true := by
  rw [freeze_eq,test_after]

end JsProof.Test262.IntegrityClients
