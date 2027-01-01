import FlowClassSearchEffectsAction
import Test262SearchEffectsTrace

/-! An abrupt action exits the method with the heap already produced.
    A later flag check, write or return is outside the executed prefix. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SearchEffects.HookFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open Objects.ArraySearch (Request Offset)
open Flow.Linear.Gate (allow found)

def last (receiver : V) : End → ResultCode V
  | .normal a => (term a).bind fun v => .done (.normal v)
  | .receiver => .done (.normal receiver)
  | .choose name yes no => .read fun h => fetch (flag h name) fun b =>
      (term (if b then yes else no)).bind fun v => .done (.normal v)
  | .fail reason => raise reason

theorem last_effect (receiver e h) : effect (last receiver e) h = e.run h receiver := by
  cases e with
  | normal t =>
    rw [last,End.run,sequence,term_effect]
    cases evalTerm h t with
    | none => rfl
    | some p => cases p; rfl
  | choose name y n =>
    rw [last,effect,End.run]
    apply Reads.visit
    intro b
    apply receiving (term_effect (if b then y else n) h)
    intros
    rfl
  | receiver | fail => rfl

def prefixActions : List Action → ResultCode Unit
  | [] => finish
  | a::rest => Flow.ObjectEffect.next (action a) fun _ => prefixActions rest

theorem actions_effect (xs h) : effect (prefixActions xs) h = actions h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons a rest ih =>
    rw [prefixActions,Flow.ObjectEffect.next,actions]
    apply receiving (action_effect a h)
    intro result t
    cases result with
    | normal => exact ih t
    | _ => rfl

theorem acts {xs h out t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (prefixActions xs) h)
      (Flow.VM.start (.done out) t) ↔ Acts h xs (out,t) := by
  rw [Flow.Linear.trace_iff,actions_effect,actions_iff]

def program (self : V) (p : Program) : ResultCode V :=
  Flow.ObjectEffect.next (prefixActions p.actions) fun _ => last self p.result

theorem program_effect (self p h) : effect (program self p) h = p.run h self := by
  rw [program,Flow.ObjectEffect.next,Program.run]
  apply receiving (actions_effect p.actions h)
  intro status t
  cases status with
  | normal => exact last_effect self _ t
  | _ => rfl

theorem committed {h t u xs a e}
    (head : Runs machine (prefixActions xs) h (.normal ()) t)
    (failure : Runs machine (action a) t (.throwValue e) u)
    (rest : List Action) (self : V) (final : End) :
    Flow.VM.Trace Flow.Linear.expansion
      (Flow.VM.start (program self ⟨xs ++ a :: rest,final⟩) h)
      (Flow.VM.start (.done (.throwValue e)) u) := by
  rw [Flow.Linear.runs_iff,actions_effect] at head
  rw [Flow.Linear.runs_iff,action_effect] at failure
  rw [Flow.Linear.trace_iff,program_effect]
  exact prefix_committed (actions_iff.mp head) failure rest self final

end JsProof.Test262.SearchEffects.HookFlow
