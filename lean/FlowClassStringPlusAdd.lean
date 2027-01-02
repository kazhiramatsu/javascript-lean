import FlowClassStringConvert
import FlowClassNormalResult
import ObjectStringPlus

/-! String addition requests both default-hint primitive conversions in order. A failed conversion preserves its heap and short-circuits the join. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TextAddition
open Objects
open Objects.Strings
open Values (Text)
open ObjectEffect (Code next chain)
open Effect (Implements)
open NormalResult (require require_iff)
variable {S Q R : Type} {sys : System (Heap S) Q R}
  {m : Coercion.Methods S Q R} {ops : Ops S}

def primitive (m : Coercion.Methods S Q R) (ops : Ops S) (v : Objects.Value) : Code S Q R Objects.Value :=
  next (Coercion.run m ops.toPrimitive none v) fun x => .done (.normal x)

theorem primitive_iff (ok : Coercion.Models sys m ops.conversion) (v) :
    Implements sys (primitive m ops v)
      (fun h => Compound.convert (Plus.arithmetic ops) .add h v) := by
  unfold primitive Compound.convert
  apply chain (Coercion.run_iff ok ops.toPrimitive none v)
  intro x
  exact Implements.done (Objects.Completion.normal x)

def sum (m : Coercion.Methods S Q R) (ops : Ops S) (x y : Objects.Value) : Code S Q R Objects.Value :=
  next (primitive m ops x) fun a =>
  next (primitive m ops y) fun b =>
    PatternActions.codec (Plus.join ops.codec .add a) b

theorem sum_iff (ok : Coercion.Models sys m ops.conversion) {x y h out t} :
    Runs sys (sum m ops x y) h out t ↔
      Compound.Calculated (Plus.arithmetic ops) .add h x y (out,t) := by
  have implemented : Implements sys (sum m ops x y)
      (fun u => Compound.calculate (Plus.arithmetic ops) .add u x y) := by
    unfold sum Compound.calculate
    apply chain (primitive_iff ok x)
    intro a
    apply chain (primitive_iff ok y)
    exact fun b => PatternActions.codec_iff (Plus.join ops.codec .add a) b
  exact implemented.trans Compound.calculate_iff

def plus (m : Coercion.Methods S Q R) (ops : Ops S) (s : Text) (v : Objects.Value) :
    Plan (Heap S) Q R Text :=
  (require (sum m ops (.primitive (.text s)) v)).bind fun
  | .primitive (.text x) => .done x
  | _ => .blocked "expected concatenated text"

theorem plus_iff (ok : Coercion.Models sys m ops.conversion) {s v h u t} :
    Runs sys (plus m ops s v) h u t ↔ Plus.Adds ops h s v u t := by
  rw [plus,Runs.bind_iff]
  constructor
  · rintro ⟨a,w,run,done⟩
    cases a with
    | primitive d =>
      cases d <;> cases done
      exact (sum_iff ok).mp (require_iff.mp run)
    | _ => cases done
  intro made
  exact ⟨.primitive (.text u),t,require_iff.mpr ((sum_iff ok).mpr made),.done⟩

end JsProof.Flow.TextAddition
