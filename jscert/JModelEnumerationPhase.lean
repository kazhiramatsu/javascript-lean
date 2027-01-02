import FlowClassCopyPlan
import FlowClassEnumeration
import ObjectEnumerateResult

/-!
Compile each internal request separately. In particular, the first key
snapshot does not precompute later descriptors or getter results.
An entry pair must be allocated before the rest of the walk starts.
The VM returns the precise prefix of events on either abrupt exit.
-/
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Enumeration
open Objects (Heap ObjectId)
open Objects.Enumerate
open Flow.Linear (Code effect sequence)
open Flow.PropertyTransfer (Handler Handles)

variable {S : Type} {ops : Ops S} {handler : Handler S} {h : Heap S}
  {code : Phase} {out : Trace S}

abbrev Result := Objects.Completion ObjectId × List Event

def prepend (es : List Event) (tail : Result) : Result := (tail.1,es ++ tail.2)

def compile (f : Objects.Arrays.Factory S) (handler : Handler S) :
    Phase → Code (Heap S) Result
  | .finish xs =>
    (Flow.Enumeration.create f xs).bind fun id => .done (.normal id,[.array xs id])
  | .pair name value k =>
    (Flow.Enumeration.create f [name,value]).bind fun id =>
      (compile f handler (k id)).bind fun tail =>
        .done (prepend [.array [name,value] id] tail)
  | .effects p k =>
    (Flow.PropertyTransfer.compile handler p).bind fun
      | (.typeError,es) => .done (.typeError,es.map .effect)
      | (.throwValue e,es) => .done (.throwValue e,es.map .effect)
      | (.normal x,es) => (compile f handler (k x)).bind fun tail =>
        .done (prepend (es.map .effect) tail)

def pack (t : Trace S) := ((t.result,t.events),t.heap)

theorem compiled (ok : Handles ops.base handler) (code : Phase) (h : Heap S) :
    effect (compile ops.factory handler code) h = (runPhase ops h code).map pack := by
  induction code generalizing h with
  | finish xs =>
    rw [compile,sequence,Flow.Enumeration.create_effect,runPhase]
    cases create ops.factory h xs with
    | none => rfl
    | some pair => cases pair; rfl
  | pair name value k ih =>
    rw [compile,sequence,Flow.Enumeration.create_effect,runPhase]
    cases create ops.factory h [name,value] with
    | none => rfl
    | some pair =>
      obtain ⟨id,t⟩ := pair
      dsimp only [Option.bind,Bind.bind]
      rw [sequence,ih id]
      cases runPhase ops t (k id) <;> rfl
  | effects p k ih =>
    rw [compile,sequence,Flow.PropertyTransfer.compiled ok,runPhase]
    cases p.run ops.base h with
    | none => rfl
    | some block =>
      rcases block with ⟨x|_|e,t,es⟩ <;> try rfl
      dsimp only [Option.bind,Bind.bind,Option.map_some,Flow.PropertyTransfer.pack]
      rw [sequence,ih x]
      cases runPhase ops t (k x) <;> rfl

def Run (ops : Ops S) (handler : Handler S) (h : Heap S) (code : Phase) (out : Trace S) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (compile ops.factory handler code) h)
    (Flow.VM.start (.done (out.result,out.events)) out.heap)

theorem run_iff (ok : Handles ops.base handler) :
    Run ops handler h code out ↔ Executes ops h code out := by
  rw [Run,Flow.Linear.trace_iff,compiled ok,← phase_iff]
  cases out
  cases runPhase ops h code with
  | none => constructor <;> intro bad <;> cases bad
  | some t =>
    cases t
    constructor <;> intro pair <;> cases pair <;> rfl

theorem allocated {api : Method} {receiver : Objects.Value} {i : ObjectId}
    (ok : Handles ops.base handler) (ran : Run ops handler h (program api receiver) out)
    (result : out.result = .normal i) : ResultArray ops out i :=
  Enumerates.array ((run_iff ok).mp ran) result

end JsProof.JSCert.Registered.Enumeration
