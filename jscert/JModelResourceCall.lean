import JModelResourceArgument

/-!
Resolve the receiver and method before materializing any arguments.
Registration checks the stack after the argument effects and looks up a
disposer only on the open path. The symbol counter survives every reply.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Disposable
open Objects Test262 Test262.ResourceStack
open GeneratorMeta (V key flag)
open Flow (Runs)
open Flow.Linear (Code machine effect fetch require require_eq sequence lookup action)
variable {k : Family} {m t u : Machine} {i : ObjectId} {x : String} {op : Method}

def deliver : Reply → Code Machine Outcome
  | (answer,h) => .read fun s => .write {s with heap := h} (.done answer)

def register (k : Family) (i : ObjectId) (r : Resources.Request) : Code Machine Outcome :=
  .read fun s => match Resources.openStack k (.object i) s.heap with
  | .error err => .done (.error (.builtin err))
  | .ok _ => fetch (Resources.prepare (hooks k) k r s.heap) fun choice =>
      fetch (Resources.commit k (.object i) r choice) deliver

def dispatch (k : Family) (i : ObjectId) (op : Method) : Request → Code Machine Outcome
  | some r => register k i r
  | none => .read fun s => fetch (perform k i op none s.heap) deliver

def invoke (k : Family) (x : String) (op : Method) : Code Machine Outcome :=
  .read fun s => fetch (ref k s x) fun receiver =>
    require (load k s.heap receiver (op.target k).1 = some (.object (op.target k).2)) <|
    (operands k op).bind (dispatch k receiver op)

def install (s : Machine) (r : Reply) : Answer := (r.1,{s with heap := r.2})

theorem register_eq (k : Family) (i : ObjectId) (r : Resources.Request) (s : Machine) :
    effect (register k i r) s =
      (Resources.register (hooks k) k (.object i) r s.heap).map (install s) := by
  rw [register,effect,Resources.register]
  cases Resources.openStack k (.object i) s.heap with
  | error e => rfl
  | ok entries =>
    cases Resources.prepare (hooks k) k r s.heap with
    | none => rfl
    | some choice =>
      rw [fetch,Option.bind_some]
      cases Resources.commit k (.object i) r choice with
      | none => rfl
      | some reply => cases reply; rfl

theorem dispatch_eq (k : Family) (i : ObjectId) (op : Method) (r : Request) (s : Machine) :
    effect (dispatch k i op r) s = (perform k i op r s.heap).map (install s) := by
  cases r with
  | some req =>
    rw [dispatch,register_eq]
    cases op <;> rfl
  | none =>
    rw [dispatch,effect]
    cases perform k i op none s.heap with
    | none => rfl
    | some r => cases r; rfl

theorem invoke_eq (k : Family) (x : String) (op : Method) (s : Machine) :
    effect (invoke k x op) s = call k s x op := by
  rw [invoke,effect,Flow.Linear.lookup]
  have map_eq (s : Machine) (a : Option Reply) :
      a.map (install s) = (a >>= fun z => some (install s z)) := by cases a <;> rfl
  apply continueAt
  intro receiver
  rw [require_eq]
  apply continueAt
  intro _
  rw [sequence,operands_eq]
  apply continueAt
  intro args
  rw [dispatch_eq,map_eq]
  rfl

theorem invoked {answer : Outcome} :
    Runs machine (invoke k x op) m answer t ↔ Called k m x op (answer,t) := by
  rw [Flow.Linear.runs_iff,invoke_eq,call_iff]

/-- A denied registration still commits effects of both arguments.
The built-in failure precedes any callback validation. -/
theorem refused {r : Resources.Request} {err : Resources.Failure}
    (base : Reads k m.heap 2 x (.object i))
    (method : Reads k m.heap i (op.target k).1 (.object (op.target k).2))
    (args : Runs machine (operands k op) m (some r) t)
    (closed : Resources.openStack k (.object i) t.heap = .error err) :
    Runs machine (invoke k x op) m (.error (.builtin err)) t := by
  apply invoked.mpr
  refine ⟨i,some r,t,_,t.heap,base,method,?_,?_,rfl⟩
  · exact (operands_eq ..).symm.trans (Flow.Linear.runs_iff.mp args)
  · have denied := Resources.denied closed (hooks k) r
    cases op <;> exact denied

end JsProof.JSCert.Registered.Disposable
