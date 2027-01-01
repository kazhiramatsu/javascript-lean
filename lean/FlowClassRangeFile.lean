import FlowClassRangeStatement

/-! Both range profiles preserve the checkpoint heap. Every split
    includes the event log, even when comparison reads invoke getters. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RangeScripts.RangeFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed allowed allow found given)
open Flow.Linear.Commands (receipt)
open SearchEffects
open Flow.Callback.Profile.LinearStore (wrap performs)
open EditScripts.EditFlow (driver borrow copyMethod borrow_effect copy_effect)

abbrev Log := List ArrayCallback.Event
abbrev runtime := Flow.Callback.Profile.machine driver

theorem compiled (ss h) :
    Flow.Callback.Profile.Performs driver h (Flow.Series.compile command ss) (execute h ss) := by
  induction ss generalizing h with
  | nil => exact .pure
  | cons s ss ih =>
    rw [Flow.Series.compile,execute]
    exact (command_exact s h).thenDo ih

def Path (h : Realm) (log : Log) (ss : List Statement) (t : Realm) (seen : Log) : Prop :=
  Flow.VM.Trace runtime.expand (Flow.VM.start (Flow.Series.compile command ss) ⟨h,log⟩)
    (Flow.VM.start (.done ()) ⟨t,seen⟩)

theorem append {h log xs ys t seen} :
    Path h log (xs ++ ys) t seen ↔
      ∃ mid events, Path h log xs mid events ∧ Path mid events ys t seen := by
  unfold Path
  rw [Flow.Series.trace_append]
  constructor
  · rintro ⟨⟨mid,events⟩,left,right⟩
    exact ⟨mid,events,left,right⟩
  · rintro ⟨mid,events,left,right⟩
    exact ⟨⟨mid,events⟩,left,right⟩

def Executed (h : Realm) (ss : List Statement) (t : Realm) : Prop :=
  ∃ seen, Path h [] ss t seen

theorem path_iff {h ss t} (log : Log) : (∃ seen, Path h log ss t seen) ↔ execute h ss = some t := by
  rw [← compiled ss h log t]
  constructor
  · rintro ⟨seen,trace⟩
    exact ⟨seen,Flow.VM.execution_iff.mp trace⟩
  · rintro ⟨seen,run⟩
    exact ⟨seen,Flow.VM.execution_iff.mpr run⟩

theorem executed_iff {h ss t} : Executed h ss t ↔ Sequence h ss t :=
  (path_iff []).trans (execute_iff ..)

theorem checkpoint {h xs ys t mid} (head : execute h xs = some mid) :
    Executed h (xs ++ ys) t ↔
      ∃ events seen, Path h [] xs mid events ∧ Path mid events ys t seen := by
  constructor
  · rintro ⟨seen,path⟩
    obtain ⟨u,events,left,right⟩ := append.mp path
    have same := Option.some.inj (head.symm.trans ((path_iff []).mp ⟨events,left⟩))
    cases same
    exact ⟨events,seen,left,right⟩
  · rintro ⟨events,seen,left,right⟩
    exact ⟨seen,append.mpr ⟨mid,events,left,right⟩⟩

def Checked (withCompare : Bool) (ss : List Statement) : Prop :=
  admitted withCompare ss = true ∧ ∃ t, Executed initial ss t

theorem checked_iff {withCompare ss} : Checked withCompare ss ↔ Completes withCompare ss := by
  constructor
  · rintro ⟨allowed,t,ran⟩
    exact ⟨allowed,t,executed_iff.mp ran⟩
  · rintro ⟨allowed,t,ran⟩
    exact ⟨allowed,t,executed_iff.mpr ran⟩

theorem split {withCompare ss mid} (early : execute initial (before ss) = some mid) :
    Checked withCompare ss ↔ admitted withCompare ss = true ∧
      ∃ final events seen, Path initial [] (before ss) mid events ∧
        Path mid events (after ss) final seen := by
  have eq : before ss ++ after ss = ss := List.take_append_drop _ _
  constructor
  · rintro ⟨ok,final,ran⟩
    rw [← eq] at ran
    exact ⟨ok,final,(checkpoint early).mp ran⟩
  · rintro ⟨ok,final,both⟩
    refine ⟨ok,final,?_⟩
    rw [← eq]
    exact (checkpoint early).mpr both

def Pass (withCompare strict : Bool) (effective : String) : Prop :=
  ∃ a b ts ss, LexedWith (ArrayScan.lexCut a b) strict effective ts ∧
    parse ts = some ss ∧ ss ≠ [] ∧ Checked withCompare ss

theorem pass_iff {withCompare strict effective} :
    Pass withCompare strict effective ↔ RangeScripts.Pass withCompare strict effective := by
  constructor
  · rintro ⟨a,b,ts,ss,lexed,parsed,ne,ran⟩
    exact ⟨a,b,ts,ss,lexed,parsed,ne,checked_iff.mp ran⟩
  · rintro ⟨a,b,ts,ss,lexed,parsed,ne,ran⟩
    exact ⟨a,b,ts,ss,lexed,parsed,ne,checked_iff.mpr ran⟩

end JsProof.Test262.RangeScripts.RangeFlow
