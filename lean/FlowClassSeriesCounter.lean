import FlowClassSeriesChoose

/-! Increment the binding before dispatch, even if no branch matches. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSeries.SeriesFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate)
open RegExpClosures (localVar write read_back)
open RegExpResult (Frame start closure)
open RegExpResult.ResultFlow (Build boot heap env field field_effect object object_effect object_iff
  create_iff assign_iff load_effect)
open RegExpArray.ArrayFlow (create create_effect)
open RegExpIterator (functionPrototype)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (path_effect resolves assign assign_effect assigned)
open StringMatchIterator (builtinExec)
open RegExpExec (lastKey execKey)
variable {h t : World} {c : Context} {p : Program} {plan : Plan}
  {name : String} {pat : RegExpSyntax.Literal} {rule : Rule} {r : Frame}

open RegExpClosures.ClosureFlow (bump bump_effect)

def count (name : String) (xs : Branches) : OutcomeCode V :=
  (bump name).bind fun _ =>
    .read fun t => fetch (localVar t name) fun
      | .primitive d => (select d xs).bind respond
      | _ => .blocked "counter changed kind"

theorem count_effect (name xs h) : effect (count name xs) h = counted name xs h := by
  rw [count,sequence,bump_effect,counted]
  cases RegExpClosures.increment h name with
  | none => rfl
  | some t =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,RegExpClosures.unit,Option.pure_def]
    rw [effect,Flow.Linear.lookup]
    rcases localVar t name with _|(_|_|_) <;> try rfl
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,selection]
    exact respond_effect _ _

theorem count_iff {xs out} :
    Runs machine (count name xs) h out t ↔ Counted name xs h (out,t) := by
  rw [Flow.Linear.runs_iff,count_effect]
  refine ⟨branched,?_⟩
  rintro ⟨n,u,pick,_,_,add,_,after,hit,gave⟩
  rw [counted,add]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [after]
  have one := Flow.Linear.runs_iff.mp (chosen_iff.mpr ⟨hit,show u = u from rfl⟩)
  rw [selection] at one
  have same := (Prod.mk.inj (Option.some.inj one)).1
  dsimp only [Option.bind_some]
  rw [same]
  exact answer_iff.mpr gave

end JsProof.Test262.RegExpSeries.SeriesFlow
