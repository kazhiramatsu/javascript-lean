import FlowClassMatchLogInstall

/-! Resolve the borrowed method only after evaluating both object literals. The returned iterator is not advanced here. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchOrder.OrderFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.Linear (machine effect sequence onBlocked resume_effect expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpCursor.CursorFlow (literalFields record_effect)
open RegExpMatch.AccessFlow (check_effect path path_effect resolves)
open StringScripts (World State proto matchKey)
open StringScripts.StringFlow (Code V OutcomeCode allocate dispatch dispatch_effect fire fires)
open RegExpCoercion.CoerceFlow (native native_iff)
variable {h t : World} {l : Log} {s : Text} {c : Context} {x : Actions}
open RegExpMatch (initial borrowedBase loan)
open RegExpMatchError.ErrorFlow (inherit inherited)
open RegExpContext.ContextFlow (Plan heapCell)
open StringFlags.FlagFlow (definePlan define_effect)
open PrimitiveHome (key)
open RegExpIterator (functionPrototype)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff)
variable {p : Program} {q : RegExpMatchAll.Result}

def applyMethod (x : Actions) (c : Context) : Code RegExpMatchAll.Result :=
  (path loan).bind fun _ =>
  (Flow.MatchAllSchedule.run (methods c x) fire (ops c x)
    (.object c.receiver) (.object c.argument)).bind fun
  | .normal result => .done result
  | _ => .blocked "expected a normal iterator result"

theorem apply_iff :
    Runs machine (applyMethod x c) h q t ↔ RegExpMatch.Resolved h loan ∧
      RegExpMatchAll.Applied (ops c x) h (.object c.receiver) (.object c.argument) (.normal q,t) := by
  constructor
  · intro ok
    obtain ⟨_,_,seen,rest⟩ := Runs.bind_iff.mp ok
    obtain ⟨ready,rfl⟩ := (path_effect ..).run.mp seen
    obtain ⟨out,u,ran,last⟩ := Runs.bind_iff.mp rest
    cases out with
    | typeError | throwValue => cases last
    | normal =>
      cases last
      exact ⟨resolves.mp ready,(Flow.MatchAllSchedule.applied (models c x) fires).mp ran⟩
  rintro ⟨seen,ran⟩
  exact .bind ((path_effect ..).run.mpr ⟨resolves.mpr seen,rfl⟩)
    (.bind ((Flow.MatchAllSchedule.applied (models c x) fires).mpr ran) .done)

def run (x : Actions) : Plan (Context × RegExpMatchAll.Result) :=
  (prepare x).bind fun c =>
  (heapCell.embed (applyMethod x c)).bind fun q => .done (c,q)

theorem run_iff :
    (∃ r, Runs machine (run x) initial (c,q) r ∧ r.heap = t) ↔ Invoked x c q t := by
  constructor
  · rintro ⟨r,seen,rfl⟩
    obtain ⟨_,w,began,rest⟩ := Runs.bind_iff.mp seen
    obtain ⟨_,_,called,done⟩ := Runs.bind_iff.mp rest
    cases done
    obtain ⟨u,applied,rfl⟩ := heapCell.frame.mp called
    exact ⟨w.heap,prepare_iff.mp ⟨w,began,rfl⟩,apply_iff.mp applied⟩
  rintro ⟨w,began,ran⟩
  obtain ⟨r,hit,rfl⟩ := prepare_iff.mpr began
  exact ⟨{r with heap := t},.bind hit (.bind (heapCell.frame.mpr
    ⟨t,apply_iff.mpr ran,rfl⟩) .done),rfl⟩

end JsProof.Test262.RegExpMatchOrder.OrderFlow
