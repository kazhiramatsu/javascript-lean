import FlowClassEditPrepare
import ObjectArrayRange

/-! Each primitive operation can be implemented by a VM subprogram.
    A copying method allocates a plain array without consulting species. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.RangeSchedule
open Objects
open Objects.ArrayRange (Action Request Ops Offset)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}

abbrev Schedule := ArrayRange.Plan

structure Methods (S Q R : Type) where
  edit : EditSchedule.Methods S Q R
  fresh : Nat → Code S Q R ObjectId
  overflow : Plan (Heap S) Q R Objects.Value

structure Models (sys : System (Heap S) Q R) (m : Methods S Q R) (ops : Ops S) : Prop where
  edit : EditSchedule.Models sys m.edit ops.edit
  fresh : ∀ n, Implements sys (m.fresh n) (fun h => ops.fresh h n)
  overflow : Implements sys m.overflow (fun h => some (ops.rangeError h))

variable {m : Methods S Q R} {ops : Ops S}

def endpoint (m : Methods S Q R) (n : Nat) (stop : Objects.Value) : Code S Q R Nat :=
  match stop with
  | .primitive .undef => .done (.normal n)
  | v => Coercion.transform (m.edit.base.convert v) (Outcome.map (ArrayEdit.relative n))

theorem endpoint_iff (ok : Models sys m ops) (n stop) :
    Implements sys (endpoint m n stop) (fun h => ArrayRange.endpoint ops h n stop) := by
  intro h out t
  cases stop with
  | object | symbol => exact ObjectEffect.map (ok.edit.base.convert _) (Outcome.map (ArrayEdit.relative n))
  | primitive d =>
    cases d with
    | undef => exact Implements.done (Objects.Completion.normal n)
    | _ => exact ObjectEffect.map (ok.edit.base.convert _) (Outcome.map (ArrayEdit.relative n))

def interval (m : Methods S Q R) (n : Nat) (a b : Objects.Value)
    (make : Nat → Nat → Schedule) : Code S Q R Schedule :=
  next (m.edit.base.convert a) fun x =>
    Coercion.transform (endpoint m n b) (Outcome.map (make (ArrayEdit.relative n x)))

theorem interval_iff (ok : Models sys m ops) (n a b f) :
    Implements sys (interval m n a b f) (fun h => ArrayRange.interval ops h n a b f) :=
  chain (ok.edit.base.convert a) fun x =>
    ObjectEffect.map (endpoint_iff ok n b) (Outcome.map (f (ArrayEdit.relative n x)))

end JsProof.Flow.RangeSchedule
