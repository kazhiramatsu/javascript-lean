import FlowTypedRangeDetachSetup
import FlowClassPrototypeWalk

/-! The getter obtains the original buffer. The hook records the
detachment first, then optionally walks and rewires the prototype
chain without recovering a new backing store. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeDetachComposition
open TypedRangeDetach
open Objects (Heap)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Ranges (Ops Request)
open TypedArrayFamily (Family Factory Features)
open TypedSetGate (isBig)
open Flow.Linear (Code effect sequence fetch require)
open Flow.TypedRanges (Port Models Command prepare prepare_iff)
open GeneratorMeta (V str)
open Values (Datum)
open DataViewFlow (Trace)
open TypedRangeComposition (step step_iff select Found found_iff Across across_iff)
open GeneratorMeta (num)
open TypedArrayStates (Layout)
open TypedArraySetup (factories)
open TypedCtorNewComposition (expect expect_iff)
variable {p : TypedRangeDetach.Program} {e : Element} {f : Factory} {n v : Nat}
  {h t : Memory} {out : Objects.Completion Command} {q : Request}
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open Flow.Linear (machine effect_of_implements onBlocked resume_effect)
open Flow.PrototypeGraph (set set_iff)

def modify (value : Nat) : Code Memory (Objects.Completion V) :=
  let failure := Flow.Plan.done (.throwValue (.undef : V))
  onBlocked ((set typed (some array)).bind fun
    | .normal true => .done (.normal (num value))
    | _ => .blocked "prototype change failed") failure

theorem modify_effect (value : Nat) (h : Memory) :
    effect (modify value) h =
      some (match Objects.Prototypes.set h typed (some array) with
        | some (.normal true,u) => (.normal (num value),u)
        | _ => (.throwValue .undef,h)) := by
  rw [modify,onBlocked,effect,resume_effect,sequence,effect_of_implements (set_iff _ _)]
  cases Objects.Prototypes.set h typed (some array) with
  | none => rfl
  | some pair =>
    rcases pair with ⟨answer,t⟩
    cases answer with
    | normal ok => cases ok <;> rfl
    | _ => rfl

def fire (hook : Hook) : Dispatcher Nat Empty Empty := fun fn self args =>
  if fn = callback ∧ self = .object holder ∧ args = [] then
    .read fun h => .write (detached h) <|
      if hook.change then modify hook.result else .done (.normal (num hook.result))
  else .done (.throwValue .undef)

theorem dispatches (hook : Hook) : Dispatches Flow.Linear.machine (fire hook) (call hook) := by
  intro fn self args h r t
  rw [Flow.Linear.runs_iff]
  unfold fire call
  dsimp only
  split
  · rw [effect,effect]
    split
    · rw [modify_effect]; rfl
    · rfl
  · rfl

def callable (v : V) := decide (v = .object callback)

def issue (p : TypedRangeDetach.Program) :=
  step (available p) (fire p.hook) callable false p.request

theorem issue_iff : Trace (issue p) h out t ↔
    Objects.TypedArrays.Ranges.Runs (TypedRangeDetach.machine p) h p.request (out,t) :=
  step_iff (dispatches p.hook) _ callable _

theorem preserved (changed : p.hook.change = true) :
    Trace (set typed (some array)) (detached start) (.normal true) (result p.hook) := by
  rw [Trace,Flow.VM.execution_iff,result,ite_eq_left changed]
  exact (set_iff typed (some array)).mpr rfl

theorem modified (ok : Trace (set typed (some array)) h (.normal true) t) :
    Objects.Prototypes.Modified h typed (some array) (.normal true,t) :=
  Objects.Prototypes.set_sound ((set_iff typed (some array)).mp (Flow.VM.execution_iff.mp ok))

end JsProof.Test262.TypedRangeDetachComposition
