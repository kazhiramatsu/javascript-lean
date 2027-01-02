import JModelAccessorEdgeInspect
import JModelSeries
import Test262AccessorSurface

/-! Keep all three observations attached to the resolved slot of the
same parsed program. Neither the symbol key nor the method identity is
chosen independently of that slot. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.AccessorEdge
open Objects (Heap ObjectId Object Descriptor Key Calls)
open Test262
open Test262.AccessorSurface
variable {s : Slot} {h t u : Heap Unit} {i j : ObjectId} {k : Key}

def Checked (p : AccessorSurface.Program) :=
  AccessorSurface.lookup p.slot.path p.slot.key = some p.slot ∧ match p with
  | .metadata a field value w e c =>
    Objects.Value.primitive value = (field.site a).original 2 ∧
      w = false ∧ e = false ∧ c = true ∧ Metadata a field
  | .direct a w e c =>
    a.desc = .data (.object 2) w e c ∧ Probing (initial a) 1 a.key (.object 2) trial w
  | .inspect a write setter getterType e c =>
    a.desc = .accessor (some 2) none e c ∧ setter = .undef ∧
      getterType = .text (Assignments.ascii "function") ∧ Inspection a write

theorem checked (p : AccessorSurface.Program) : Verified p ↔ Checked p := by
  cases p with
  | metadata =>
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => AccessorEdge.metadata
  | direct =>
    exact and_congr_right fun _ => and_congr_right fun _ => probing
  | inspect =>
    exact and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => AccessorEdge.inspect

theorem file {W Q R : Type} {sys : Flow.System W Q R} {start : W}
    {src : String} {strict : Bool} :
    AccessorSurface.Pass strict src ↔
      Accepted sys start AccessorSurface.lexAll AccessorSurface.parse strict src Checked :=
  Series.file checked

end JsProof.JSCert.Registered.AccessorEdge
