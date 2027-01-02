import FlowClassStringUnitWalk

/-! Successful execution certifies both source columns and all typed
    iterations through the first false test. Return the final index. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringUnits.UnitFlow
open Values (Text Number)
open GeneratorMeta (V key)
open Objects (Heap ObjectId)
open Objects.Strings.Series (fromCode single addition Sum)
open Objects.Assign (indexKey)
open Flow.Linear (effect sequence machine insist fetch expectTrue Confirms)
open Flow.Linear.Query (Reads)
open AccessorCatalogue (realm callable)

theorem backward {p i xs ys n t} (seen : Flow.Runs machine (walk p i xs ys) p.heap n t) :
    Matches p.column.convert xs ys ∧ Iterate p i n ∧ t = p.heap := by
  induction xs generalizing i ys with
  | nil =>
    cases ys with
    | cons => rw [walk] at seen; cases seen
    | nil =>
      rw [walk,Flow.Runs.bind_iff] at seen
      obtain ⟨_,_,check,last⟩ := seen
      obtain ⟨stop,rfl⟩ := (Confirms.test _ _).run.mp check
      cases last
      exact ⟨.done,.stop (by cases e : test p n; rfl; rw [e] at stop; cases stop),rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => rw [walk] at seen; cases seen
    | cons y ys =>
      rw [walk,Flow.Runs.bind_iff] at seen
      obtain ⟨_,_,head,tail⟩ := seen
      obtain ⟨first,rfl⟩ := row_iff.mp head
      obtain ⟨rest,trace,final⟩ := ih tail
      exact ⟨.step first.agrees rest,first.next trace,final⟩

def loop (p : Table) : Code Nat :=
  (expectTrue (decide (p.last < 65536))).bind fun _ =>
  (expectTrue (decide (p.xs.length = p.last+1))).bind fun _ =>
  walk p 0 p.xs p.ys

def Trace (p : Table) (n : Nat) (t : Heap Unit) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (loop p) p.heap) (Flow.VM.start (.done n) t)

theorem loop_iff {p n t} : Trace p n t ↔ Complete p ∧ Iterate p 0 n ∧ t = p.heap := by
  rw [Trace,Flow.VM.execution_iff,loop,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,small,tail⟩
    obtain ⟨bound,rfl⟩ := (Confirms.test _ _).run.mp small
    obtain ⟨_,_,length,run⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨size,rfl⟩ := (Confirms.test _ _).run.mp length
    obtain ⟨pairs,walked,last⟩ := backward run
    exact ⟨⟨of_decide_eq_true bound,of_decide_eq_true size,pairs⟩,walked,last⟩
  rintro ⟨ok,history,rfl⟩
  rw [history.deterministic ok.loop]
  exact ⟨_,_,(Confirms.test _ _).run.mpr ⟨decide_eq_true ok.bound,rfl⟩,
    .bind ((Confirms.test _ _).run.mpr ⟨decide_eq_true ok.length,rfl⟩)
      (forward ok (start ok) ok.paired)⟩

theorem end_index {p n t} (ran : Trace p n t) :
    n = p.xs.length ∧ n = p.ys.length ∧ t = p.heap := by
  obtain ⟨ok,walked,rfl⟩ := loop_iff.mp ran
  obtain ⟨left,right⟩ := ok.result walked
  exact ⟨left,right,rfl⟩

end JsProof.Test262.StringUnits.UnitFlow
