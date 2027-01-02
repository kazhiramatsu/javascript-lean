import FlowClassRegExpFoldCall

/-! Keep property checks attached to the receiver's stored flags.
    A local case modifier never edits these accessors. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpFold.FoldFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine Confirms expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code)
open StringFlags (Realm Scope original)
open RegExpModifier (Source canEnter ctorName proto Query accessor Case initial)
open RegExpModifier.ModifierFlow (in_alphabet pattern_ascii extract valid_string valid_options
  scopeAfter property getter_effect accept)
open RegExpContext.ContextFlow (heapCell Plan)
open RegExpMatch.AccessFlow (check_effect)
open Values (Text Datum)
open RegExpFault (Input)
open RegExpSyntax (Chars)

open Flow.OrdinaryAccess (unchanged)

theorem property_iff {scope p i h f b u} (brand : original scope i = some p.flags) :
    Runs machine (property scope i f b) h () u ↔ Observed scope p i h (.property f b) u := by
  rw [property,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨hit,t,first,done⟩
    obtain ⟨searched,rfl⟩ := unchanged.mp first
    split at done
    next yes =>
      subst hit
      have found := search_iff.mpr searched
      obtain ⟨expected,rfl⟩ := (getter_effect b brand found).run.mp done
      have same := of_decide_eq_true expected
      subst b
      exact .property found rfl (StringFlags.flag brand f found)
    next => rw [Flow.Linear.runs_iff] at done;cases done
  · intro seen
    cases seen with
    | property found eq _ =>
      refine ⟨_,_,unchanged.mpr ⟨search_iff.mp found,rfl⟩,?_⟩
      rw [ite_eq_left rfl]
      exact (getter_effect b brand found).run.mpr ⟨decide_eq_true eq,rfl⟩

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
    rw [run_effect] at entered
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

end JsProof.Test262.RegExpFold.FoldFlow
