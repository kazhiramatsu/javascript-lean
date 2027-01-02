import FlowClassStringChain

/-! Each chained observation may append more method results before
    checking the strict-disequality guard or the SameValue assertion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCalls.CallFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine emit expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open PrimitiveHome (key)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode get get_effect fire fires allocate)
open Flow.Linear (effect_of_implements)
open StringCalls.ArgumentFlow (input input_effect asText asText_effect)
open ArgumentFlow (args_effect)
open StringSplit.SplitFlow (load)
open Flow.StringPlan (compile)

def concat (a : Datum) : List Chain → Code Datum
  | [] => .done a
  | x :: xs => (chain x).bind fun d => fetch (combine a d) fun b => concat b xs

theorem concat_iff {a xs h v u} :
    Flow.Runs machine (concat a xs) h v u ↔ Combined a xs h v u := by
  induction xs generalizing a h v u with
  | nil =>
    rw [concat,Flow.Runs.done_iff]
    exact ⟨fun ⟨eq,s⟩ => eq ▸ s ▸ Combined.done,fun yes => by cases yes; exact ⟨rfl,rfl⟩⟩
  | cons x xs ih =>
    rw [concat,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨d,t,hit,go⟩
      rw [Flow.Linear.runs_iff,Flow.Linear.lookup,Option.bind_eq_bind,Assign.bind_some_iff] at go
      obtain ⟨b,eq,last⟩ := go
      exact .next (chain_iff.mp hit) eq (ih.mp (Flow.Linear.runs_iff.mpr last))
    intro yes
    cases yes with
    | next called eq rest =>
      refine ⟨_,_,chain_iff.mpr called,?_⟩
      rw [eq]
      exact ih.mpr rest

theorem test_iff {v test} : Test.check v test = true ↔ Test.Holds v test := by
  refine ⟨Test.holds,?_⟩
  cases test with
  | strict d =>
    dsimp only [Test.check,Test.Holds]
    cases Harness.strict v d <;> intro eq <;> cases eq <;> rfl
  | same d => exact (Harness.same_iff v d).mpr

def checkObservation (o : Observation) : Code Unit :=
  (chain o.head).bind fun d =>
  (concat (observe o.inspectType d) o.rest).bind fun v =>
  expectTrue (Test.check v o.test)

theorem checkObservation_iff {o h u} :
    Flow.Runs machine (checkObservation o) h () u ↔ Observed h o u := by
  rw [checkObservation,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨d,t,hit,go⟩
    obtain ⟨v,s,combined,last⟩ := Flow.Runs.bind_iff.mp go
    obtain ⟨ok,rfl⟩ := (Confirms.test _ _).run.mp last
    exact ⟨d,t,v,chain_iff.mp hit,concat_iff.mp combined,test_iff.mp ok⟩
  rintro ⟨d,t,v,hit,combined,ok⟩
  exact ⟨d,t,chain_iff.mpr hit,Flow.Runs.bind_iff.mpr
    ⟨v,u,concat_iff.mpr combined,(Confirms.test _ _).run.mpr ⟨test_iff.mpr ok,rfl⟩⟩⟩

end JsProof.Test262.StringCalls.CallFlow
