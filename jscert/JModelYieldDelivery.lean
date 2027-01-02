import JModelYieldProtocolVisits
import FlowLinearPort
import FlowLinearChange
import Test262YieldDelegateComplete

/-!
A yielded object is returned by identity and keeps its captured iterator. Other exits finish the body, execute cleanup in order, then install the completed status.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Delegation
open Test262
open YieldDelegate (Query Response Event Phase Host Receipt)
open Flow (Runs Visits)

open YieldDelegate (Memory deliver)
open Flow.Linear (Code action effect update update_eq store store_then sequence)

variable {S A : Type} {host : Host S} {s t : S} {q : Query}
  {code : Code S A} {a : A}

def frame : Flow.Linear.Projection S S :=
  Flow.Linear.projection id (fun _ h => h) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def localCode (code : Code S A) : Task S A :=
  Flow.Linear.Port.includeCode frame code

theorem local_iff : Runs (system host) (localCode code) s a t ↔ effect code s = some (a,t) := by
  rw [localCode,Flow.Linear.Port.runs]
  exact ⟨fun ⟨_,ok,eq⟩ => (by rw [eq]; exact ok),fun ok => ⟨t,ok,rfl⟩⟩

theorem local_quiet : ¬ Reached host (localCode code) s q := by
  rintro ⟨_,vis⟩
  exact Flow.Linear.Port.visits vis

def cleanup : List YieldDelegate.Effect → Code Memory Unit
  | [] => .done ()
  | e :: es => (update fun h => e.apply {} h).bind fun _ => cleanup es

theorem cleaned (h : Memory) (es : List YieldDelegate.Effect) :
    store (cleanup es) h = YieldDelegate.effects {} h es := by
  induction es generalizing h with
  | nil => rfl
  | cons e es ih =>
    rw [cleanup,store_then,update_eq,YieldDelegate.effects]
    cases e.apply {} h with
    | none => rfl
    | some => exact ih _

def settle (i : Nat) (reply : Response) : Code Memory Response :=
  .action (fun h => some (h.settle i reply)) "generator settlement"

def completed (i : Nat) (out : YieldDelegate.Exit) : Code Memory Response :=
  .read fun s =>
    (Flow.Plan.action (fun h : Memory => h.finishBody out) "generator body").bind fun reply =>
      (cleanup s.generator.cleanup).bind fun _ => settle i reply

theorem completed_eq (i : Nat) (out : YieldDelegate.Exit) (s : Memory) :
    effect (completed i out) s = (do
      let (reply,t) ← s.finishBody out
      let u ← YieldDelegate.effects {} t s.generator.cleanup
      return u.settle i reply) := by
  rw [completed,effect,sequence,action]
  cases s.finishBody out with
  | none => rfl
  | some p =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.resume,cleaned]
    cases YieldDelegate.effects {} p.2 s.generator.cleanup with
    | none => rfl
    | some h => exact action (fun u : Memory => some (u.settle i p.1)) "generator settlement" h

def release (i : Nat) : YieldDelegate.Exit → Code Memory Response
  | .yield record answer => .read fun s =>
    .write (s.bind i (.generator (.waiting record))) (.done (.ok (.object answer)))
  | out => completed i out

theorem release_eq (i : Nat) (receipt : Receipt Memory) :
    effect (release i receipt.outcome) receipt.state = deliver i receipt := by
  obtain ⟨out,s,ev⟩ := receipt
  cases out with
  | yield => rfl
  | _ => exact completed_eq _ _ _

end JsProof.JSCert.Registered.Delegation
