import JModelAtomicGate
import Test262AtomicWaitGate
import FlowSeries

/-!
Replay index, value and timeout coercions in order. A pending operation
is an open boundary to the waiting implementation. An immediate answer
does not require an implementation of the queue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.WaitEvents
open Test262 Test262.AtomicWaitGate
open AtomicAccess (Fault)
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
abbrev Outcome := Except Fault Nat
abbrev ResumePlan (S : Type) := Pending → Code S Outcome
variable {S : Type} {s t : S} {mark : Record S} {xs : List Event} {v : Outcome}

def record (mark : Record S) (event : Event) : Code S Unit :=
  .read fun h => .write (mark h event) (.done ())

def publish (mark : Record S) := Flow.Series.compile (record mark)

theorem history_iff : Ends (publish mark xs) s () t ↔ xs.foldl mark s = t := by
  induction xs generalizing s with
  | nil => exact AsyncMachine.relation.trans Flow.Series.empty
  | cons e es ih =>
    rw [AsyncMachine.relation,publish,Flow.Series.cons,List.foldl_cons]
    constructor
    · rintro ⟨u,first,rest⟩
      rw [record,Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff] at first
      cases first.2
      exact ih.mp (AsyncMachine.relation.mpr rest)
    · intro eq
      exact ⟨_,Flow.Runs.read_iff.mpr (Flow.Runs.write_iff.mpr .done),
        AsyncMachine.relation.mp (ih.mpr eq)⟩

def answer (k : ResumePlan S) : AtomicWaitGate.Next → Code S Outcome
  | .done a => .done a.value
  | .pending p => k p

def execute (r : Route) (mark : Record S) (k : ResumePlan S) : Code S Outcome :=
  (publish mark r.log).bind fun _ => answer k r.next

theorem dispatch {r : Route} {k : ResumePlan S} :
    Ends (execute r mark k) s v t ↔ Ends (answer k r.next) (r.log.foldl mark s) v t := by
  rw [execute,AsyncMachine.bind]
  constructor
  · rintro ⟨⟨⟩,u,history,rest⟩
    cases history_iff.mp history
    exact rest
  · exact fun ok => ⟨_,_,history_iff.mpr rfl,ok⟩

def resume (ops : Resume S) : ResumePlan S := fun p =>
  .action (fun s => some (ops p s)) "unsupported waiting operation"

theorem matches_call {c : Call} {l : Layout} {defs : Declarations} {ops : Resume S} :
    Ends (execute (c.route l defs) mark (resume ops)) s v t ↔
    c.eval l defs mark ops s = (v,t) := by
  rw [dispatch,← Call.sound,Route.replay]
  cases (c.route l defs).next with
  | done a => rw [answer,AsyncMachine.relation,Flow.Runs.done_iff,Prod.mk.injEq]
  | pending p => rw [answer,resume,AsyncMachine.action_iff,Option.some.injEq]

theorem stopped_iff {c : Call} {l : Layout} {defs : Declarations} {a : Answer} :
    Stops l defs c a xs ↔
      ∀ (T : Type) (mark : Record T) (k : ResumePlan T) s,
        Ends (execute (c.route l defs) mark k) s a.value (xs.foldl mark s) := by
  constructor
  · intro ok T m k s
    rw [dispatch,route_iff.mpr ok]
    exact AsyncMachine.relation.mpr .done
  · intro run T m ops s
    exact matches_call.mp (run _ m (resume ops) s)

end JsProof.JSCert.Registered.WaitEvents
