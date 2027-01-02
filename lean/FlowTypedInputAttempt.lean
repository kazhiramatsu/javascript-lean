import FlowTypedInputGenerator
import FlowTypedSequenceConstruct
import FlowClassOrdinarySet
import FlowLinearOptional

/-! Install a replacement iterator using OrdinarySet. When the
iterator is absent the length read and its ToNumber conversion are
separate steps. No failing path can attach a backing store. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputComposition
open TypedInput
open TypedStaticGate (State Event Memory iteratorKey errorObject)
open TypedStaticGate.Id (src)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays.ObjectInput (shared)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features Visits)
open Flow.Linear (Code machine effect sequence fetch require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key num)
variable {p : TypedInput.Program} {s : Source} {e : Element} {h t : Memory}
  {out : End TypedStaticGate.State} {a : TypedInput.Attempt} {w : Write}
open TypedIntrinsic (dispatch dispatches)
open Objects.Assign (lengthKey)
open Objects.ArraySearch (truncate toLength)
open Flow.TypedSequence (Constructed construct_iff)
open Flow.Linear (continue_eq)

def update (s : Source) (w : Write) : Code Memory Unit :=
  match w.value with
  | none => .done ()
  | some v => .read fun h =>
    (Flow.OrdinaryAccess.set (dispatch (call s)) src iteratorKey v (.object src)
      h.nodes.length).bind fun
      | .normal true => .done ()
      | _ => .blocked "iterator was not installed"

theorem update_iff : Trace (update s w) h () t ↔ Updated s h w t := by
  rw [Trace,Flow.VM.execution_iff,update,Updated]
  cases w.value with
  | none => exact ⟨fun ran => by cases ran; rfl,fun eq => by cases eq;exact .done⟩
  | some v =>
    dsimp only
    rw [Runs.read_iff,Runs.bind_iff,Objects.set_iff,
      ← Flow.OrdinaryAccess.set_iff (dispatches (call s))]
    constructor
    · rintro ⟨answer,_,run,last⟩
      cases answer with
      | normal b => cases b <;> cases last; exact run
      | _ => cases last
    · exact fun ran => ⟨.normal true,t,ran,.done⟩

def size (s : Source) (i : Nat) : Code Memory (Objects.Completion Nat) :=
  (Flow.TypedSequence.get (ops s).hooks i lengthKey).bind fun
    | .typeError => .done .typeError
    | .throwValue e => .done (.throwValue e)
    | .normal v =>
      fetch ((Objects.Strings.Codec.mk (fun _ => none) (fun _ => none)
        (fun _ => none)).asNumber v) fun raw =>
          .done (raw.map fun n => toLength (truncate n))

theorem size_effect (s : Source) (i : Nat) (h : Memory) :
    effect (size s i) h = length s h i := by
  rw [size,sequence,Flow.TypedSequence.get_effect,length]
  apply continue_eq
  rintro ⟨result,u⟩
  cases result with
  | normal x =>
    rw [Objects.Outcome.bind]
    apply Flow.Linear.lookup_eq
    exact fun _ => rfl
  | _ => rfl

def port (s : Source) : Flow.TypedSequence.Port TypedStaticGate.State where
  length := size s
  construct := fun _ _ => .blocked "source construction does not call a static constructor"
  put := fun _ _ _ => .blocked "no data attached"

theorem models (s : Source) : Flow.TypedSequence.Models (port s) (shared (ops s)) :=
  ⟨size_effect s,fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩

def observed (s : Source) (a : TypedInput.Attempt) (out : End TypedStaticGate.State) : Code Unit Unit :=
  require (out.phase = s.context.1) <| require (out.heap.extra.log = s.context.2) <|
    require (out.heap.extra.bad = false) <|
      require (TypedStaticGate.thrown a.testError out = true) (.done ())

def Derived (s : Source) (a : TypedInput.Attempt) (e : Element) (h : Memory) (out : End TypedStaticGate.State) :=
  Constructed (port s) (ops s) e request h out ∧ Trace (observed s a out) () () ()

theorem derived_iff : Derived s a e h out ↔ Derivation s a e h out := by
  rw [Derived,construct_iff (models s),observed,Trace,Flow.VM.execution_iff,
    require_iff,require_iff,require_iff,require_iff,TypedStaticGate.throws_iff]
  exact ⟨fun ⟨ran,phase,log,safe,caught,_⟩ =>
    ⟨ran,fun _ other => other.unique ran,phase,log,safe,caught⟩,
    fun d => ⟨d.action,d.stopped,d.trace,d.safe,d.caught,.done⟩⟩

end JsProof.Test262.TypedInputComposition
