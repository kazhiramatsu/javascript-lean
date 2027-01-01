import FlowClassLiteralCallback
import FlowClassLinearGuard

/-! The inductive Written judgment allows creation of an own field.
    The executable writeAt check also requires a pre-existing own
    field. Use the same ordinary Set plan with a separate entry guard. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 11000
namespace JsProof.Test262.ObjectLiteral.LiteralFlow
open Values (Datum Text)
open Objects
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements isolate)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

def assign (i : ObjectId) (k : Text) (d : Datum) : Code Unit :=
  .read fun h =>
  (Flow.OrdinaryAccess.set fire i (.string k) (.primitive d) (.object i) h.nodes.length).bind fun
    | .normal true => .done ()
    | _ => .blocked "ordinary write failed"

def assignResult (h : Store) (i : ObjectId) (k : Text) (d : Datum) : Option Store := do
  let (.normal true,t) ←
    Objects.set invoke h i (.string k) (.primitive d) (.object i) h.nodes.length | none
  return t

theorem assigned (i k d h) :
    effect (assign i k d) h = (assignResult h i k d).map receipt := by
  rw [assign,effect,sequence,effect_of_implements (Flow.OrdinaryAccess.set_iff dispatch ..),
    assignResult]
  cases Objects.set invoke h i (.string k) (.primitive d) (.object i) h.nodes.length with
  | none => rfl
  | some p => rcases p with ⟨⟨_|_⟩|_|_,_⟩ <;> rfl

theorem assign_iff {h i k d t} :
    Flow.Runs machine (assign i k d) h () t ↔
      Objects.Set invoke h i (.string k) (.primitive d) (.object i) h.nodes.length
        (.normal true,t) := by
  rw [Flow.Linear.Commands.exact_run (assigned i k d h),Objects.set_iff,assignResult]
  cases Objects.set invoke h i (.string k) (.primitive d) (.object i) h.nodes.length with
  | none => exact ⟨(fun x => nomatch x),(fun x => nomatch x)⟩
  | some p =>
    rcases p with ⟨⟨_|_⟩|_|_,_⟩ <;> constructor <;> intro eq <;> cases eq <;> rfl

def write (requireOwn : Bool) (x : String) (k : Text) (d : Datum) : Code Unit :=
  (receiverOf x).bind fun i =>
  if requireOwn then
    .read fun h => fetch (h.node i) fun o =>
    insist (o.own (.string k)).isSome (assign i k d)
  else assign i k d

theorem written {h x k d t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (write false x k d) h)
      (Flow.VM.start (.done ()) t) ↔ Written h x k d t := by
  rw [Flow.VM.execution_iff,write,Flow.Runs.bind_iff]
  have read : ∀ i u, Flow.Runs machine (receiverOf x) h i u ↔ receiver h x = some i ∧ h = u :=
    fun _ _ => Flow.Linear.returning (receiver_effect x h)
  constructor
  · rintro ⟨i,u,a,b⟩
    obtain ⟨seen,rfl⟩ := (read i u).mp a
    exact ⟨i,seen,assign_iff.mp b⟩
  · rintro ⟨i,seen,b⟩
    exact ⟨i,h,(read i h).mpr ⟨seen,rfl⟩,assign_iff.mpr b⟩

theorem write_effect (x k d h) :
    effect (write true x k d) h = (writeAt h x k d).map receipt := by
  rw [write,writeAt]
  apply after (receiver_effect x h)
  intro i
  rw [ite_eq_left rfl,effect]
  apply found
  intro o
  apply allow
  exact fun _ => assigned i k d h

end JsProof.Test262.ObjectLiteral.LiteralFlow
