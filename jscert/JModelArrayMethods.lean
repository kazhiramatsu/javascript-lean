import FlowLinear
import FlowClassEditRun
import FlowClassRangeRun

/-!
Implement primitive array hooks individually. The search, update and
range schedulers retain control of the order, work budget and exceptions.
All hooks may be replaced by any other implementation of the same effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ArrayMethods
open Objects Flow
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}

def search (ops : ArraySearch.Ops S) : IndexSearch.Methods S Q R where
  box v := .action (fun h => ops.box h v) "unsupported receiver"
  get i k := .action (fun h => ops.get h i k) "unsupported property read"
  has i k := .action (fun h => ops.has h i k) "unsupported presence check"
  convert v := .action (fun h => ops.convert h v) "unsupported integer conversion"

theorem search_ok (ops : ArraySearch.Ops S) : IndexSearch.Models sys (search ops) ops :=
  ⟨fun _ => Implements.action _ _,fun _ _ => Implements.action _ _,
    fun _ _ => Implements.action _ _,fun _ => Implements.action _ _⟩

def edit (ops : ArrayEdit.Ops S) : EditSchedule.Methods S Q R where
  base := search ops.base
  allocate i n := .action (fun h => ops.allocate h i n) "unsupported result allocation"
  create i k v := .action (fun h => ops.create h i k v) "unsupported result property"
  put i k v := .action (fun h => ops.put h i k v) "unsupported assignment"
  erase i k := .action (fun h => ops.erase h i k) "unsupported deletion"

theorem edit_ok (ops : ArrayEdit.Ops S) : EditSchedule.Models sys (edit ops) ops :=
  ⟨search_ok _,fun _ _ => Implements.action _ _,fun _ _ _ => Implements.action _ _,
    fun _ _ _ => Implements.action _ _,fun _ _ => Implements.action _ _⟩

def range (ops : ArrayRange.Ops S) : RangeSchedule.Methods S Q R where
  edit := edit ops.edit
  fresh n := .action (fun h => ops.fresh h n) "unsupported plain array allocation"
  overflow := .action (fun h => some (ops.rangeError h)) "range error creation"

theorem range_ok (ops : ArrayRange.Ops S) : RangeSchedule.Models sys (range ops) ops := by
  refine ⟨edit_ok _,fun _ => Implements.action _ _,?_⟩
  intro h v t
  rw [range,Runs.action_iff]

variable {h t : Heap S} {v : Objects.Completion Objects.Value} {limit : Nat}

theorem edit_iff {ops : ArrayEdit.Ops S} {r : ArrayUpdate.Request} :
    VM.Trace Linear.expansion (VM.start (EditSchedule.invoke (edit ops) r limit) h)
      (VM.start (.done v) t) ↔ ∃ n, ArrayUpdate.Executes ops h r (v,t) n ∧ n ≤ limit :=
  EditSchedule.invoked (edit_ok _)

theorem range_iff {ops : ArrayRange.Ops S} {r : ArrayRange.Request} :
    VM.Trace Linear.expansion (VM.start (RangeSchedule.invoke (range ops) r limit) h)
      (VM.start (.done v) t) ↔ ∃ n, ArrayRange.Executes ops h r (v,t) n ∧ n ≤ limit :=
  RangeSchedule.invoked (range_ok _)

end JsProof.JSCert.Registered.ArrayMethods
