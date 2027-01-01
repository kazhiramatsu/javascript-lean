import FlowTemporalBoundaryProgress

/-!
Read the expected position and clock from the reference slot, then
compare the projected result payload. The zoned case uses the same
plain-date-time projection as the existing helper proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundaryComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TemporalBoundary (Host Entry Source Start variables cursor)
open TopLevel (Env)
open TemporalDense
variable {S α : Type} {w t u m : World S} {a b l : Calendars}
  {i j h id : ObjectId} {k : Nat} {v z out : DateValue} {d : Amount} {src : Source}
  {r : Host} {strict sub back : Bool} {p : Params} {pr : TemporalBoundary.Program}
  {e f g : Env} {ds : List (Entry Amount)} {xs : List (Entry Start)}

open TemporalMerge (Expected project plain ReferenceDay)
open TemporalBoundary (expected Compare)
variable {exp : Expected}

def observe (p : Params) (exp : Expected) (z : DateValue) : Plan S :=
  before (fun _ _ => ReferenceDay z p exp.deriveDay) <|
    before (fun _ _ => (project p.kind z).family = (plain p.kind).family) <|
      before (fun _ _ => decode p.system p.kind z.place.year (project p.kind z) = some exp.view) <|
        check fun _ _ => clockNs (project p.kind z) = exp.view.time.map (fun t => (t.ns : Int))

theorem observe_iff : Pass (observe p exp z) w a t b ↔
    TemporalMerge.Observed exp p z ∧ t = w ∧ b = a := by
  rw [observe,before_iff,before_iff,before_iff,check_iff]
  exact ⟨fun ⟨ref,ty,values,time,eq⟩ => ⟨⟨ref,ty,values,time⟩,eq⟩,
    fun ⟨h,eq⟩ => ⟨h.reference,h.type,h.fields,h.time,eq⟩⟩

def observations (r : Host) (p : Params) (i j : ObjectId) (v z : DateValue) : Plan S :=
  before (fun w a => At r.host p z w a j) <|
    before (fun w a => At r.host p v w a i) <|
      before (fun w _ => ∃ x, w.internal i = some x ∧
        decode p.system p.kind v.place.year x = some (expected p v).view ∧
        clockNs x = (expected p v).view.time.map (fun t => (t.ns : Int))) <|
        observe p (expected p v) z

theorem observations_iff : Pass (observations r p i j v z) w a t b ↔
    Compare r p w a i j v z ∧ t = w ∧ b = a := by
  rw [observations,before_iff,before_iff,before_iff,observe_iff]
  exact ⟨fun ⟨actual,target,supplied,checked,eq⟩ =>
    ⟨⟨actual,target,supplied,checked⟩,eq⟩,
    fun ⟨h,eq⟩ => ⟨h.actual,h.target,h.supplied,h.checked,eq⟩⟩

end JsProof.Test262.TemporalBoundaryComposition
