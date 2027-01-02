import FlowClassLineage
import ObjectInvoke

/-! Invoke uses ToObject only for the lookup target. Both the property
getter and the method receive the original value. A method returning
a non-primitive is forwarded unchanged to its caller. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Flow.LocaleInvocation
open Objects (Heap ObjectId Key)
open Objects.Invocation (Operations Retrieved Applied Invoked)
open Effect (Implements)
open Linear (machine)
open ObjectEffect (Code next chain)
variable {S : Type}
abbrev Reply (S : Type) := Code S Empty Empty Objects.Value

structure Methods (S : Type) where
  get : ObjectId → Key → Objects.Value → Reply S
  call : ObjectId → Objects.Value → List Objects.Value → Reply S

structure Models (m : Methods S) (ops : Operations S) : Prop where
  get : ∀ i k v, Implements machine (m.get i k v) fun h => ops.get h i k v
  call : ∀ i v args, Implements machine (m.call i v args) fun h => ops.call h i v args

variable {m : Methods S} {ops : Operations S} {v fn : Objects.Value}
  {k : Key} {args : List Objects.Value} {out : Objects.Completion Objects.Value}
  {h t : Heap S}

def lookup (ops : Operations S) (m : Methods S) (v : Objects.Value) (k : Key) : Reply S :=
  next (PrototypeGraph.coerce ops.realm v) fun i => m.get i k v

theorem lookup_iff (ok : Models m ops) (v k) :
    Implements machine (lookup ops m v k) fun h => Objects.Invocation.getV ops h v k := by
  have coerce : Implements machine (PrototypeGraph.coerce ops.realm v)
      (fun h => Objects.Lineage.coerce ops.realm h v) := by
    intro h out t
    rw [Linear.runs_iff,PrototypeGraph.coerce_effect]
  intro h out t
  exact chain coerce fun i => ok.get i k v

def apply (ops : Operations S) (m : Methods S) (v : Objects.Value) (args : List Objects.Value) :
    Objects.Value → Reply S
  | .object id => .read fun h =>
      if ops.callable h id then m.call id v args else .done .typeError
  | _ => .done .typeError

theorem apply_iff (ok : Models m ops) (v args fn) :
    Implements machine (apply ops m v args fn)
      (fun h => Objects.Invocation.apply ops h v args fn) := by
  cases fn with
  | object i =>
    intro h out t
    dsimp only [apply,Objects.Invocation.apply]
    rw [Runs.read_iff]
    cases ops.callable h i with
    | true => exact ok.call i v args
    | false => exact Implements.done _
  | _ => exact Implements.done _

def invoke (ops : Operations S) (m : Methods S) (v : Objects.Value) (k : Key)
    (args : List Objects.Value) : Reply S :=
  next (lookup ops m v k) (apply ops m v args)

theorem invoke_iff (ok : Models m ops) (v k args) :
    Implements machine (invoke ops m v k args)
      fun h => Objects.Invocation.invoke ops h v k args :=
  chain (lookup_iff ok v k) (apply_iff ok v args)

theorem retrieval (ok : Models m ops) :
    VM.Trace Linear.expansion (VM.start (lookup ops m v k) h) (VM.start (.done out) t) ↔
      Retrieved ops h v k (out,t) :=
  (Implements.trace (lookup_iff ok v k)).trans Objects.Invocation.getV_iff

theorem application (ok : Models m ops) :
    VM.Trace Linear.expansion (VM.start (apply ops m v args fn) h) (VM.start (.done out) t) ↔
      Applied ops h v args fn (out,t) :=
  (Implements.trace (apply_iff ok v args fn)).trans Objects.Invocation.apply_iff

theorem invoked (ok : Models m ops) :
    VM.Trace Linear.expansion (VM.start (invoke ops m v k args) h) (VM.start (.done out) t) ↔
      Invoked ops h v k args (out,t) :=
  (Implements.trace (invoke_iff ok v k args)).trans Objects.Invocation.invoke_iff

end JsProof.Flow.LocaleInvocation
