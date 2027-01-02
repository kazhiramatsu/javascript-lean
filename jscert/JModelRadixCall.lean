import JModelAsyncMachine
import FlowClassOrdinaryGet
import FlowLinearIsolate
import Test262RadixScript

/-!
The target object used for Get and the receiver of toString need not
coincide. Use the original primitive for the call, even when Get used
a temporary wrapper. Lookup and the brand check precede conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.RadixCall
open Test262 Test262.NumberRadix
open Flow.Linear (Code effect sequence machine isolate)
open AsyncMachine (Ends)
abbrev Observer := Objects.Calls BoxedBrand.State
abbrev Store := BoxedBrand.World
variable {call : Observer} {x : Target} {a : Argument} {o : NumberRadix.Outcome}
  {t : Store}

def fire (call : Observer) : Flow.OrdinaryAccess.Dispatcher BoxedBrand.State Empty Empty :=
  fun fn receiver args => Flow.Linear.emit (call fn receiver args)

theorem dispatch (call : Observer) :
    Flow.OrdinaryAccess.Dispatches machine (fire call) call := by
  intro _ _ _ _ _ _
  rw [Flow.Linear.runs_iff]
  rfl

def lookup (call : Observer) (x : Target) :=
  Flow.OrdinaryAccess.get (fire call) x.base (PrimitiveHome.key "toString") x.receiver 2

theorem found (call : Observer) (x : Target) :
    Ends (lookup call x) x.heap (.normal (.object methodId)) x.heap :=
  AsyncMachine.relation.mpr
    ((Flow.OrdinaryAccess.get_iff (dispatch call) _ _ _ _).mpr
      (Objects.get_iff.mp (resolves x call)))

def payload (x : Target) : Code Store Values.Datum :=
  AsyncMachine.observe fun h => BoxedBrand.unbox .number h.extra.slots x.receiver

theorem brand (x : Target) : Ends (payload x) x.heap (.number x.number) x.heap :=
  AsyncMachine.observe_iff.mpr ⟨BoxedBrand.unbox_iff.mpr (receiver x),rfl⟩

def invoke (call : Observer) (x : Target) (a : Argument) : Code Store NumberRadix.Outcome :=
  (lookup call x).bind fun
    | .normal (.object id) => Flow.Linear.insist (decide (id = methodId))
      ((payload x).bind fun
        | .number n => Flow.Linear.fetch (converted n a) Flow.Plan.done
        | _ => .blocked "expected a Number receiver")
    | _ => .blocked "missing Number.prototype.toString"

theorem effect_of_call (call : Observer) (x : Target) (a : Argument) :
    effect (invoke call x a) x.heap = (evaluate x a).map (fun r => (r,x.heap)) := by
  rw [invoke,sequence,Flow.Linear.trace_iff.mp (found call x)]
  change effect ((payload x).bind fun
    | .number n => Flow.Linear.fetch (converted n a) Flow.Plan.done
    | _ => .blocked "expected a Number receiver") x.heap = _
  rw [sequence,Flow.Linear.trace_iff.mp (brand x),evaluate,
    BoxedBrand.unbox_iff.mpr (receiver x)]
  cases eq : converted x.number a <;> simp only [Bind.bind,Option.bind,eq] <;> rfl

theorem invoke_iff :
    Ends (invoke call x a) x.heap o t ↔ evaluate x a = some o ∧ x.heap = t := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,effect_of_call]
  constructor
  · intro ok
    obtain ⟨v,read,eq⟩ := Objects.Assign.map_some ok
    cases eq
    exact ⟨read,rfl⟩
  · rintro ⟨read,rfl⟩
    rw [read]
    rfl

theorem range_first {W B : Type} {h u : W} {b : B}
    (outside : ∀ r, a.offset = .natural r → ¬ Valid r)
    (next : NumberRadix.Outcome × Store → Code W B) :
    Ends ((isolate x.heap (invoke call x a)).bind next) h b u ↔
      Ends (next (.range,x.heap)) h b u := by
  have run : Ends (isolate x.heap (invoke call x a)) h (.range,x.heap) h :=
    Flow.Linear.isolate_trace.mpr ⟨invoke_iff.mpr ⟨invalid_first _ _ outside,rfl⟩,rfl⟩
  rw [AsyncMachine.bind]
  constructor
  · rintro ⟨_,_,actual,rest⟩
    obtain ⟨rfl,rfl⟩ := AsyncMachine.unique actual run
    exact rest
  · exact fun rest => ⟨_,_,run,rest⟩

end JsProof.JSCert.Registered.RadixCall
