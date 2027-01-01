import FlowClassRegExpModifierRead

/-! Queries share the receiver and the heap, including previous writes
    to lastIndex. A property query consults the flags slots, whereas
    test runs the contextual matcher with its local modifications. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpModifier.ModifierFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World)
open StringScripts.StringFlow (Code V get get_effect fires fire)
open Flow.Linear (Confirms expectTrue effect_of_implements)
open RegExpMatch.AccessFlow (check_effect assign assign_effect assigned)
open RegExpFault (ascii Input)
open RegExpSyntax (Chars)
open RegExpContext (Literal)
open StringFlags (Scope Realm original)
open RegExpContext.ContextFlow (heapCell Plan remember)
open RegExpConstructor (raw zero)

open RegExpContext.ContextFlow (run run_iff)
open RegExpCore (AnswerId)

def accept (expected : Bool) : Objects.Completion AnswerId → Code Unit
  | .normal a => expectTrue (decide (a.isSome = expected))
  | _ => .blocked "abrupt test call"

def query (scope : Scope) (p : Literal) (i : ObjectId) : Query → Code Unit
  | .test s b => (run p.rule i .test (.text s)).bind (accept b)
  | .property f b => property scope i f b

theorem query_iff {scope p i h q u} (brand : original scope i = some p.flags) :
    Runs machine (query scope p i q) h () u ↔ Observed scope p i h q u := by
  cases q with
  | property => exact property_iff brand
  | test s b =>
    rw [query,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨out,t,hit,done⟩
      cases out with
      | normal a =>
        obtain ⟨eq,rfl⟩ := (Confirms.test _ (decide (a.isSome = b))).run.mp done
        exact .test (run_iff.mp hit) (of_decide_eq_true eq)
      | _ => rw [Flow.Linear.runs_iff] at done;cases done
    · intro seen
      cases seen with
      | @test _ a _ _ invoked expected =>
        exact ⟨.normal a,_,run_iff.mpr invoked,
          (Confirms.test _ _).run.mpr ⟨decide_eq_true expected,rfl⟩⟩

theorem result_iff {scope p i h q u} (brand : original scope i = some p.flags) :
    inspect p i h q = some u ↔ Observed scope p i h q u := by
  refine ⟨observed brand,?_⟩
  intro ok
  cases ok with
  | test hit expected =>
    have entered := Flow.Linear.runs_iff.mp (run_iff.mpr hit)
    rw [RegExpContext.ContextFlow.run_effect] at entered
    rw [inspect,entered]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ite_eq_left expected]
  | property found eq _ =>
    rw [inspect,ite_eq_left ⟨search_iff.mp found,eq⟩]

def scriptPlan (scope : Scope) (p : Literal) (i : ObjectId) (qs : List Query) :=
  Flow.Series.compile (query scope p i) qs

theorem queries_iff {scope p i h qs u} (brand : original scope i = some p.flags) :
    Runs machine (scriptPlan scope p i qs) h () u ↔ tests p i h qs = some u := by
  rw [scriptPlan]
  induction qs generalizing h with
  | nil =>
    rw [Flow.Series.empty,tests]
    exact ⟨congrArg some,Option.some.inj⟩
  | cons q qs ih =>
    rw [Flow.Series.cons,tests,Option.bind_eq_bind,Assign.bind_some_iff]
    constructor
    · rintro ⟨t,first,tail⟩
      exact ⟨_,(result_iff brand).mpr ((query_iff brand).mp first),ih.mp tail⟩
    · rintro ⟨t,first,tail⟩
      exact ⟨_,(query_iff brand).mpr ((result_iff brand).mp first),ih.mpr tail⟩

end JsProof.Test262.RegExpModifier.ModifierFlow
