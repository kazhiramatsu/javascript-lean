import JModelIteratorFromOpen
import FlowClassStringConvert
import ObjectIteratorGate

/-!
Iterator argument validation supports both editions of the limit test. Object conversion performs the actual property gets and method invocations before the numeric codec runs. A range error is allocated in the conversion’s final heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorGate
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
variable {S : Type}
open Iteration.Guard (Edition Need Limit)
open Assignment.Closing (returnKey)
open IteratorConversion (V)
variable {c : Iteration.Guard.Context S} {ed : Edition} {need : Need}
  {h t : Heap S} {arg : V} {i : ObjectId}

def coercions (context : Iteration.Guard.Context S) : Flow.Coercion.Methods S Empty Empty where
  get id k := IteratorConversion.get context.hooks id k (.object id)
  callable := context.callable
  call fn self args := match fn with
    | .object f => emit (context.hooks.call f self args)
    | _ => .blocked "conversion method is not an object"

theorem models (context : Iteration.Guard.Context S) :
    Flow.Coercion.Models Flow.Linear.machine (coercions context) context.numeric.conversion := by
  refine ⟨?_,fun _ _ => rfl,?_⟩
  · intro id k h v z
    rw [Flow.Linear.runs_iff]
    change effect (IteratorConversion.get context.hooks id k (.object id)) h = some (v,z) ↔ _
    rw [IteratorConversion.get_eq]
    rfl
  · intro fn self args h r t
    rw [Flow.Linear.runs_iff]
    cases fn with
    | object f =>
      change effect (emit (context.hooks.call f self args)) h = some (r,t) ↔ _
      rw [emit_effect]
      rfl
    | _ => rfl

def decideCount (context : Iteration.Guard.Context S) (ed : Edition) :
    Objects.Completion Values.Number → Code (Heap S) (Objects.Completion (Option Limit))
  | .normal n => match Iteration.Guard.count ed n with
    | some k => .done (.normal (some k))
    | none => (emit context.rangeError).bind fun e => .done (.throwValue e)
  | .typeError => .done .typeError
  | .throwValue e => .done (.throwValue e)

theorem count_eq (context : Iteration.Guard.Context S) (ed : Edition)
    (r : Objects.Completion Values.Number) (h : Heap S) :
    effect (decideCount context ed r) h = some (Iteration.Guard.decideCount context ed (r,h)) := by
  cases r with
  | normal n =>
    rw [decideCount,Iteration.Guard.decideCount]
    cases Iteration.Guard.count ed n with
    | some => rfl
    | none => dsimp only; rw [sequence,emit_effect]; rfl
  | _ => rfl

def validate (context : Iteration.Guard.Context S) (ed : Edition) (arg : V) :
    Need → Code (Heap S) (Objects.Completion (Option Limit))
  | .none => .done (.normal none)
  | .function => .read fun h =>
    if context.callable h arg then .done (.normal none) else .done .typeError
  | .limit => (Flow.PatternActions.number (coercions context) context.numeric arg).bind
    (decideCount context ed)

theorem validate_eq (context : Iteration.Guard.Context S) (ed : Edition) (arg : V)
    (need : Need) (h : Heap S) :
    effect (validate context ed arg need) h = Iteration.Guard.validate context ed h arg need := by
  cases need with
  | none => rfl
  | function =>
    rw [validate,effect,Iteration.Guard.validate]
    cases context.callable h arg <;> rfl
  | limit =>
    rw [validate,sequence,Flow.Linear.effect_of_implements
        (Flow.PatternActions.number_iff (ops:=context.numeric) (models context) arg),
        Iteration.Guard.validate]
    cases Strings.toNumber context.numeric h arg with
    | none => rfl
    | some pair =>
      obtain ⟨r,t⟩ := pair
      exact count_eq context ed r t

theorem validate_iff {out : Objects.Completion (Option Limit)} :
    Ends (validate c ed arg need) h out t ↔ Iteration.Guard.Validated c ed h arg need (out,t) := by
  rw [relation,Flow.Linear.runs_iff,validate_eq,Iteration.Guard.validate_iff]

end JsProof.JSCert.Registered.IteratorGate
