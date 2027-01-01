import FlowClassInheritedStatement

/-! One execution covers instantiation, construction, method dispatch,
    callback control and assertions. Cut points expose the exact heap and log. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.InheritedScripts.InheritFlow
open Objects CallbackScripts
open Flow (Runs)
open Flow.Linear (effect sequence emit insist fetch)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (allow found given receiving changed)
open Flow.Linear.Commands (receipt)
open Flow.Callback.Profile (machine Accounts Performs bounded)
open Flow.Callback.Profile.LinearStore (wrap framed)
open Objects.ArrayCallback (Event Trail Executes)

abbrev RuntimePath (fs : Table) (h : Realm) (log : Log) (ss : List Command)
    (t : Realm) (seen : Log) : Prop :=
  Flow.VM.Trace (runtime fs).expand
    (Flow.VM.start (Flow.Series.compile (command fs) ss) ⟨h,log⟩)
    (Flow.VM.start (.done ()) ⟨t,seen⟩)

theorem append {fs h log xs ys t seen} :
    RuntimePath fs h log (xs ++ ys) t seen ↔
      ∃ mid events, RuntimePath fs h log xs mid events ∧ RuntimePath fs mid events ys t seen := by
  unfold RuntimePath
  rw [Flow.Series.trace_append]
  constructor
  · rintro ⟨⟨mid,events⟩,left,right⟩
    exact ⟨mid,events,left,right⟩
  · rintro ⟨mid,events,left,right⟩
    exact ⟨⟨mid,events⟩,left,right⟩

theorem compiled (fs ss h) :
    Flow.Callback.Profile.Performs (CallbackScripts.ops fs) h
      (Flow.Series.compile (command fs) ss) (run fs h ss) := by
  induction ss generalizing h with
  | nil => exact .pure
  | cons s ss ih =>
    rw [Flow.Series.compile,run]
    exact (command_exact fs s h).thenDo ih

theorem path_iff {fs h ss t} (log : Log) :
    (∃ seen, RuntimePath fs h log ss t seen) ↔ Sequence fs h ss t := by
  rw [← run_iff,← compiled fs ss h log t]
  exact ⟨fun ⟨ev,p⟩ => ⟨ev,Flow.VM.execution_iff.mp p⟩,
    fun ⟨ev,p⟩ => ⟨ev,Flow.VM.execution_iff.mpr p⟩⟩

def Checked (p : Program) : Prop :=
  p.items.any called = true ∧ p.items.any tested = true ∧
    ∃ fs start final events, Started p fs start ∧ RuntimePath fs start [] p.items final events

theorem checked_iff {p} : Checked p ↔ Completes p := by
  constructor
  · rintro ⟨used,tested,fs,start,final,ev,ready,steps⟩
    exact ⟨used,tested,fs,start,final,started_iff.mp ready,(path_iff []).mp ⟨ev,steps⟩⟩
  · rintro ⟨used,tested,fs,start,final,ready,steps⟩
    obtain ⟨ev,path⟩ := (path_iff []).mpr steps
    exact ⟨used,tested,fs,start,final,ev,started_iff.mpr ready,path⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith InheritedScripts.lexAll strict effective ts ∧
    InheritedScripts.parse ts = some p ∧ Checked p

theorem pass_iff {strict effective} :
    Pass strict effective ↔ InheritedScripts.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,lexed,parsed,ran⟩
    exact ⟨ts,p,lexed,parsed,checked_iff.mp ran⟩
  · rintro ⟨ts,p,lexed,parsed,ran⟩
    exact ⟨ts,p,lexed,parsed,checked_iff.mpr ran⟩

end JsProof.Test262.InheritedScripts.InheritFlow
