import FlowClassZeroAllocate

/-! The captured object can be issued once. The same post-call heap supplies a null result at the next request. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpZero.ZeroFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpClosures (localVar write Reply unsupported)
open RegExpCursor.CursorFlow (protect protect_effect locked_iff)
open RegExpMatch.AccessFlow (path_effect resolves assign assign_effect assigned)
open RegExpIterator (functionPrototype)
open RegExpExec (zeroKey lastKey execKey)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringMatchIterator (builtinExec)
variable {h t : World} {s : Text} {c : Context} {p : Program}
  {i : ObjectId} {e : Effect} {v : V}

def supply : Plan → OutcomeCode V
  | .direct => directPlan
  | .once .. => .read fun h => fetch (localVar h pending) fun v =>
      if v = exhausted then .done (.normal exhausted) else issuePlan v

theorem supply_effect (b h) : effect (supply b) h = execute b h := by
  cases b with
  | direct => exact direct_effect h
  | once e s =>
    rw [supply,effect,Flow.Linear.lookup,execute]
    cases localVar h pending with
    | none => rfl
    | some d =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      by_cases empty : d = exhausted
      · rw [ite_eq_left empty,ite_eq_left empty]
        rfl
      rw [ite_eq_right empty,ite_eq_right empty]
      exact issue_effect h d

theorem single_issue (first : localVar h pending = some v) (yes : v ≠ exhausted)
    (e : Effect) (s : Text) :
    ∃ j fn t, Runs machine (supply (.once e s)) h (.normal (.object j)) t ∧
      h.node j = none ∧ t.node j = some (proto 0 [(zeroKey,.accessor (some fn) none true true)]) ∧
      localVar t reader = some (.object fn) ∧ localVar t captured = some v ∧
      Runs machine (supply (.once e s)) t (.normal exhausted) t := by
  obtain ⟨j,fn,w,made,fresh,node,bound⟩ := issued h v
  have done := after_issue h e s v
  have kept := (cells h v).2
  rw [made] at done kept
  refine ⟨j,fn,w,?_,fresh,node,bound,kept,?_⟩
  · rw [Flow.Linear.runs_iff,supply_effect,hit first yes,made]
  rw [Flow.Linear.runs_iff,supply_effect]
  exact done

end JsProof.Test262.RegExpZero.ZeroFlow
