import FlowWithEvalAssign
import FlowLinearIsolate
import FlowTryFlowRun
import Test262WithCaptureControl

/-!
A machine has a lexical chain and a store. Heap-only expressions
receive the chain for lookup but cannot replace it. Lifted expressions
commit the new heap to the caller and retain its chain on all returns.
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

abbrev Eval (A : Type) := State → Option (A × Store)
abbrev Block := Code State (TryFlow.Result V)

def saved (s : State) (p : A × Store) : A × State := (p.1,⟨s.chain,p.2⟩)

def Models (x : Code State A) (f : Eval A) := ∀ s, effect x s = (f s).map (saved s)

def project (x : Code State A) (s : State) : Option (A × Store) :=
  (effect x s).map (fun r => (r.1,r.2.heap))

theorem project_iff {x : Code State A} {a : A} :
    project x s = some (a,h) ↔ ∃ t, Trace x s a t ∧ t.heap = h := by
  rw [project]
  constructor
  · cases eq : effect x s with
    | none => intro no; cases no
    | some z => intro ok; cases ok; exact ⟨_,trace_iff.mpr eq,rfl⟩
  · rintro ⟨t,ran,rfl⟩;rw [trace_iff.mp ran]; rfl

def inStore (x : Chain → Code Store A) : Code State A := .read fun s =>
  (isolate s.heap (x s.chain)).bind fun z => .write ⟨s.chain,z.2⟩ (.done z.1)

theorem inStore_eq (x : Chain → Code Store A) (s : State) :
    effect (inStore x) s = (effect (x s.chain) s.heap).map (saved s) := by
  rw [inStore,effect,sequence,isolate_eq]
  cases effect (x s.chain) s.heap <;> rfl

theorem inStore_iff {x : Chain → Code Store A} {a : A} :
    Trace (inStore x) s a t ↔ Trace (x s.chain) s.heap a t.heap ∧ t.chain = s.chain := by
  rw [Trace,trace_iff,inStore_eq,Trace,trace_iff]
  constructor
  · cases eq : effect (x s.chain) s.heap with
    | none => intro no; cases no
    | some z => intro ok;cases ok;exact ⟨rfl,rfl⟩
  · rintro ⟨ok,same⟩;rw [ok];cases t;dsimp at same;cases same;rfl

variable {x : Code State A} {f : Eval A}

theorem projected (law : Models x f) (s) : project x s = f s := by
  rw [project,law s];cases f s <;> rfl

theorem with_step (law : Models x f) (k : A → Code State B) (s) :
    effect (x.bind k) s = (f s >>= fun r => effect (k r.1) ⟨s.chain,r.2⟩) := by
  rw [sequence,law s];cases f s <;> rfl

theorem with_store (law : Models x f) (k : A → Code State Unit) (s) :
    store (x.bind k) s = (f s >>= fun r => store (k r.1) ⟨s.chain,r.2⟩) := by
  rw [store_bind,law s];cases f s <;> rfl

theorem with_project (law : Models x f) (k : A → Code State B) (s) :
    project (x.bind k) s = (f s >>= fun r => project (k r.1) ⟨s.chain,r.2⟩) := by
  rw [project,with_step law];cases f s <;> rfl

theorem after {x : Code State Unit} {y : Code State A} (s) :
    project (x.bind fun _ => y) s = (store x s >>= project y) := by
  rw [project,resume];cases store x s <;> rfl

def load (name : String) (r : Record) := inStore fun rs => WithEvalComposition.load (ctx name) rs r

theorem load_eq (name r) : Models (load name r) (WithCapture.load name r) := by
  intro s
  rw [load,inStore_eq,WithEvalComposition.load_eq]; rfl

def normal (x : Block) : Code State Unit :=
  x.bind fun
  | .normal _ => .done ()
  | _ => .blocked "expected ordinary completion"

theorem normal_eq {x : Block} (law : ∀ s, effect x s = op s) (s) :
    store (normal x) s = WithCapture.normal op s := by
  rw [normal,store_bind,law,WithCapture.normal]
  apply continue_eq;rintro ⟨out,t⟩;cases out <;> rfl

end JsProof.Test262.WithCaptureComposition
