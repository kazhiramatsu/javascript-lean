import FlowClassCopyMethods
import FlowClassLinearScope
import ObjectBoxing

/-! A direct Object call may allocate, return the input object, or
    delegate to ToObject. Reuse the assignment VM interpreter for
    coercion, splitting the primitive wrapper into allocation and
    registration. The trace includes the ToObject event list. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ObjectWrapper
open Objects (ObjectId Heap)
open Objects.Boxing (Mode Realm Trace)
open Linear (Code effect machine sequence emit)
open PropertyTransfer (Handler Handles Answer pack)
variable {S : Type}

def wrap (r : Realm S) (v : Objects.Value) : Code (Heap S) (Objects.Completion ObjectId) :=
  Linear.fetch (Objects.Assign.wrapper r.wrapperPrototype v) fun o =>
  (emit (fun s => s.allocate o)).bind fun i =>
  .read fun t =>
  .write {t with extra := r.remember t.extra i v} (.done (.normal i))

theorem wrap_effect (r : Realm S) (v h) :
    effect (wrap r v) h = Objects.Assign.freshBox r.wrapperPrototype r.remember h v := by
  rw [wrap,Objects.Assign.freshBox]
  cases Objects.Assign.wrapper r.wrapperPrototype v <;> rfl

def reject : OrdinaryAccess.Dispatcher S Empty Empty := fun _ _ _ => .done .typeError

def handler (r : Realm S) : Handler S
  | _,.box v => wrap r v
  | _,req => PropertyTransfer.assignment reject r.ops.box req

theorem handles (r : Realm S) : Handles r.ops (handler r) := by
  have no : OrdinaryAccess.Dispatches machine reject
      (fun _ _ _ (h : Heap S) => (.typeError,h)) := by
    intro _ _ _
    exact Effect.Implements.done _
  intro A req h
  cases req with
  | box v => exact wrap_effect r v h
  | keys i => exact PropertyTransfer.assignment_iff no r.ops.box (.keys i) h
  | own i k => exact PropertyTransfer.assignment_iff no r.ops.box (.own i k) h
  | read i k => exact PropertyTransfer.assignment_iff no r.ops.box (.read i k) h
  | write i k v => exact PropertyTransfer.assignment_iff no r.ops.box (.write i k v) h

def compile (r : Realm S) (mode : Mode) (v : Objects.Value) :
    Code (Heap S) (Answer ObjectId) :=
  match Objects.Boxing.fresh r mode v with
  | some proto =>
    (emit (fun s => s.allocate (Objects.Boxing.blank proto))).bind fun id =>
    .done (.normal id,[])
  | none => PropertyTransfer.compile (handler r) (Objects.Assign.toObject v)

theorem compiled (r : Realm S) (mode v h) :
    effect (compile r mode v) h = (Objects.Boxing.run r h mode v).map pack := by
  rw [compile,Objects.Boxing.run]
  cases Objects.Boxing.fresh r mode v with
  | some => rfl
  | none => exact PropertyTransfer.compiled (handles r) ..

theorem execution_iff {r : Realm S} {h mode v} {out : Trace S} :
    VM.Trace Linear.expansion (VM.start (compile r mode v) h)
      (VM.start (.done (out.result,out.events)) out.heap) ↔
      Objects.Boxing.Executes r h mode v out := by
  rw [Linear.trace_iff,compiled,← Objects.Boxing.run_iff]
  cases Objects.Boxing.run r h mode v with
  | none => exact ⟨(fun e => nomatch e),fun e => nomatch e⟩
  | some p =>
    rcases out with ⟨a,t,l⟩
    rcases p with ⟨b,u,m⟩
    exact ⟨(fun e => by cases e; rfl),fun e => by cases e; rfl⟩

end JsProof.Flow.ObjectWrapper
