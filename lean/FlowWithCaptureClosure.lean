import FlowWithCaptureScope
import FlowClassOrdinaryBuild
import Test262WithCaptureClosure

/-!
A closure captures the current list of records. Function entry
uses the saved chain together with the current heap. Return restores
the caller's chain and passes back the callee's heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.WithCaptureComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Completion)
open WithCapture (Memory Store State Chain Record Action ctx make data variableSlot)
open GeneratorMeta (V key num flag)
open WithEval (globalScope environment)
open ReturnFlowComposition (follow follow_eq invoke invoke_eq)
variable {A B : Type} {s t u : State} {h g : Store} {v : V} {op : Action}

abbrev Right := Chain → Code Store V
def Side (f : Right) (rhs : Chain → WithEval.RHS Memory) :=
  ∀ rs h, effect (f rs) h = rhs rs h

def constant (v : V) : Right := fun _ => .done v
theorem constant_eq (v) : Side (constant v) (WithCapture.constant v) := fun _ _ => rfl

def capture (asName name : String) (owner : Record) : Right := fun rs =>
  (Flow.OrdinaryAccess.fresh {properties := GeneratorMeta.metadata asName 0}).bind fun id =>
    .read fun t => .write {t with extra := {t.extra with code :=
      (id,⟨name,rs,owner⟩)::t.extra.code}} (.done (.object id))

theorem capture_eq (asName name owner) :
    Side (capture asName name owner) (WithCapture.capture asName name owner) := fun _ _ => rfl

def writeUsing (c : Objects.Compound.Env.Context Memory) (owner : Record) (right : Right)
    (declare : Bool) : Block :=
  (inStore fun rs => WithEvalComposition.assign c rs owner (right rs)).bind fun value =>
    .done (.normal (if declare then none else some value))

def write (name : String) (owner : Record) (right : Right) (declare : Bool := false) :=
  writeUsing (ctx name) owner right declare

theorem write_eq {f rhs} (law : Side f rhs) (name owner declare s) :
    effect (write name owner f declare) s = WithCapture.write name owner rhs declare s := by
  rw [write,writeUsing,sequence,inStore_eq,WithEvalComposition.assign_eq (law _),
    WithCapture.write,WithCapture.assign]
  cases WithEval.assign (ctx name) s.chain owner (rhs s.chain) s.heap <;> rfl

def close (dest name : String) (owner : Record) :=
  write dest globalScope (capture dest name owner) true

theorem close_eq (dest name owner s) :
    effect (close dest name owner) s = WithCapture.close dest name owner s :=
  write_eq (capture_eq dest name owner) dest globalScope true s

def returning (name : String) (owner : Record) : Block :=
  (load name owner).bind fun v => .done (.returned v)

theorem returning_eq (name owner s) :
    effect (returning name owner) s = WithCapture.returning name owner s := by
  rw [returning,with_step (load_eq name owner),WithCapture.returning]; rfl

def returned (rs : Chain) (body : Block) : Code Store V := .read fun h =>
  (isolate ⟨rs,h⟩ (invoke .undef body)).bind fun r =>
    match r.1 with
    | .ok v => .write r.2.heap (.done v)
    | .error _ => .blocked "abrupt function"

theorem returned_eq {body : Block} (law : ∀ s, effect body s = op s) (rs h) :
    effect (returned rs body) h = WithCapture.returned op ⟨rs,h⟩ := by
  rw [returned,effect,sequence,isolate_eq,invoke_eq law,WithCapture.returned]
  cases ReturnFlow.invoke .undef op ⟨rs,h⟩ with
  | none => rfl
  | some p => obtain ⟨out,t⟩ := p;cases out <;> rfl

def receive : V → Code Store V
  | .object i => .read fun h =>
    fetch (WithCapture.find i h.extra.code) fun c =>
      returned c.saved (returning c.name c.owner)
  | _ => .blocked "expected callable"

theorem receive_eq (i h) :
    effect (receive (.object i)) h = (do
      let c ← WithCapture.find i h.extra.code
      c.run h) := by
  rw [receive,effect,Flow.Linear.lookup]
  apply continue_eq;intro c
  exact returned_eq (returning_eq c.name c.owner) c.saved h

def call (name : String) : Code State V :=
  inStore fun rs => (WithEvalComposition.load (ctx name) rs globalScope).bind receive

theorem call_eq (name) : Models (call name) (WithCapture.call name) := by
  intro s
  rw [call,inStore_eq,sequence,WithEvalComposition.load_eq,WithCapture.call,WithCapture.load]
  apply congrArg
  apply continue_eq;rintro ⟨x,h⟩
  cases x with
  | object i => exact receive_eq ..
  | _ => rfl

end JsProof.Test262.WithCaptureComposition
