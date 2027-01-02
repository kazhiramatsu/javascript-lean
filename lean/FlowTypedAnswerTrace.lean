import FlowTypedAnswerInspect
import FlowIndependent
import FlowTypedTransferBatch

/-! Simultaneous agreement of the direct typed traversal and the
property-key scan. They must reconstruct the same result, final
heap and complete log. Each actual callback has its own body trace. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedAnswerComposition
open TypedAnswer
open TypedArrayStates (Layout target targetId callbackId)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.ArrayCallback (Trail)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open ByteConversions (Column)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {t : Trial} {xs : Column} {out : Trail Nat} {a : Snapshot}
  {e : Element} {le : Bool} {f : Factory} {mem : Bytes} {l : Layout} {n : Nat}
  {b : TypedAnswer.Batch} {k : Family}
open DataViewFlow (Trace)
open TypedSpan (Every every)
variable {trials rest : List Trial}

def Result (t : Trial) (xs : Column) (a : Snapshot) (out : Trail Nat) :=
  Typed.KeyTrace body t (t.plan xs) TypedAnswer.initial out ∧
  Trace (inspect t xs a out) () () ()

def Run (t : Trial) (xs : Column) (a : Snapshot) (out : Trail Nat) :=
  Typed.Trace body t (read xs) (t.plan xs) TypedAnswer.initial out ∧ Result t xs a out

theorem invoked (ran : Run t xs a out) {ev : Objects.ArrayCallback.Event}
    {inv : Objects.ArrayCallback.Invocation} (seen : ev ∈ out.events) (got : ev.call = some inv) :
    ∃ h result u, Trace (body t inv) h result u ∧ Issued t.body h inv (result,u) := by
  obtain ⟨h,r,u,apply,step⟩ := ran.1.called (supported _ _) seen got
  exact ⟨h,r,u,step,TypedAnswer.issued apply⟩

theorem run_iff : Run t xs a out ↔ Observed xs t a out := by
  constructor
  · intro ran
    obtain ⟨scalar,extra,bounded,physical,answer,calls⟩ := inspect_iff.mp ran.2.2
    refine ⟨scalar,extra,(Typed.keys_iff (supported t xs).function).mp ran.2.1,
      (Typed.trace_iff (supported _ _)).mp ran.1,bounded,physical,?_,answer,calls⟩
    intro ev mem call eq
    obtain ⟨h,r,u,_,event⟩ := invoked ran mem eq
    exact ⟨h,(r,u),event⟩
  · intro old
    exact ⟨(Typed.trace_iff (supported _ _)).mpr old.trace,
      (Typed.keys_iff (supported t xs).function).mpr old.execution,inspect_iff.mpr
        ⟨old.scalar,old.arguments,old.bounded,old.physical,old.result,old.count⟩⟩

def Calls (l : Layout) (n : Nat) (xs : Column) (a : Snapshot) (trials : List Trial) :=
  Flow.Independent.Trace (Entry.machine body).expand ⟨TypedAnswer.initial,[]⟩
    (fun t : Trial => Typed.walk t (read xs) (t.plan xs) (t.plan xs).loop.begin 0 xs.length)
    (fun t result w => Opened t l n ∧ Result t xs a ⟨result,w.heap,w.log.reverse⟩) trials

theorem each_iff {A : Type} {ok : A → Prop} {ys : List A} :
    Every ok ys ↔ ∀ y ∈ ys, ok y :=
  TypedTransferPlans.each True.intro (fun _ _ => Iff.rfl) ys

theorem calls_iff : Calls l n xs a trials ↔
    Every (fun t => Opens t l n ∧ ∃ out, Observed xs t a out) trials := by
  rw [Calls,Flow.Independent.trace_iff,each_iff]
  constructor
  · intro all t m
    obtain ⟨result,⟨heap,log⟩,path,opened,checked⟩ := all t m
    refine ⟨opened_iff.mp opened,⟨result,heap,log.reverse⟩,run_iff.mp ⟨?_,checked⟩⟩
    rw [Typed.Trace]
    dsimp only
    rw [List.reverse_reverse]
    exact path
  · intro all t m
    obtain ⟨opened,out,observed⟩ := all t m
    have run := run_iff.mpr observed
    refine ⟨out.result,⟨out.heap,out.events.reverse⟩,run.1,opened_iff.mpr opened,?_⟩
    dsimp only
    rw [List.reverse_reverse]
    exact run.2

theorem append : Calls l n xs a (trials ++ rest) ↔ Calls l n xs a trials ∧ Calls l n xs a rest :=
  Flow.Independent.append_iff

end JsProof.Test262.TypedAnswerComposition
