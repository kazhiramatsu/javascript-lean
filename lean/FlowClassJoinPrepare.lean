import FlowClassSearchMethods
import ObjectArrayJoin

/-! An array converted by a string or pattern operand still reads length,
    coerces its delimiter, and visits indices on the same heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.JoinSchedule
open Objects
open Values (Text Number)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
open ArrayJoin (Ops)

structure Methods (S Q R : Type) where
  base : IndexSearch.Methods S Q R
  text : Objects.Value → Code S Q R Text

structure Models (sys : System (Heap S) Q R) (m : Methods S Q R) (ops : Ops S) : Prop where
  base : IndexSearch.Models sys m.base ops.base
  text : ∀ v, Implements sys (m.text v) (fun h => ops.text h v)

variable {m : Methods S Q R} {ops : Ops S}

def measure (m : Methods S Q R) (i : ObjectId) : Code S Q R Nat :=
  next (m.base.get i Assign.lengthKey) fun v =>
    Coercion.transform (m.base.convert v) (Outcome.map ArraySearch.toLength)

theorem measure_iff (ok : Models sys m ops) (i) :
    Implements sys (measure m i) (fun h => ArrayJoin.measure ops h i) :=
  chain (ok.base.get i Assign.lengthKey)
    (fun v => ObjectEffect.map (ok.base.convert v) (Outcome.map ArraySearch.toLength))

def separator (m : Methods S Q R) : Objects.Value → Code S Q R Text
  | .primitive .undef => .done (.normal [44])
  | v => m.text v

theorem separator_iff (ok : Models sys m ops) (v) :
    Implements sys (separator m v) (fun h => ArrayJoin.delimiter ops h v) := by
  cases v with
  | primitive d =>
    cases d with
    | undef => exact Implements.done _
    | _ => exact ok.text _
  | _ => exact ok.text _

def prepare (m : Methods S Q R) (r sep : Objects.Value) : Code S Q R ArrayJoin.Plan :=
  next (IndexSearch.boxed m.base r) fun i =>
    next (measure m i) fun len =>
      Coercion.transform (separator m sep) (Outcome.map fun s => ⟨i,len,s⟩)

theorem prepare_iff (ok : Models sys m ops) (r sep) :
    Implements sys (prepare m r sep) (fun h => ArrayJoin.prepare ops h r sep) :=
  chain (IndexSearch.boxed_iff ok.base r) fun i =>
    chain (measure_iff ok i) fun len =>
      ObjectEffect.map (separator_iff ok sep) (Outcome.map fun s => ArrayJoin.Plan.mk i len s)

def element (m : Methods S Q R) : Objects.Value → Code S Q R Text
  | .primitive .null | .primitive .undef => .done (.normal [])
  | v => m.text v

theorem element_iff (ok : Models sys m ops) (v) :
    Implements sys (element m v) (fun h => ArrayJoin.element ops h v) := by
  cases v with
  | primitive d =>
    cases d with
    | null | undef => exact Implements.done _
    | _ => exact ok.text _
  | _ => exact ok.text _

def read (m : Methods S Q R) (i k : Nat) :=
  next (m.base.get i (Assign.indexKey k)) (element m)

theorem read_iff (ok : Models sys m ops) (i k) :
    Implements sys (read m i k) (fun h => ArrayJoin.read ops h i k) :=
  chain (ok.base.get i (Assign.indexKey k)) (element_iff ok)

end JsProof.Flow.JoinSchedule
