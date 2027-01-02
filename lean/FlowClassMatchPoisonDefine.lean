import FlowClassRegExpSiteWorld
import FlowClassRegExpSiteCatch
import FlowLinearIsolate
import Test262RegExpMatchPoison

/-! Custom species constructs a literal, defines an own accessor, then returns the matcher with that heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchPoison.PoisonFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence isolate expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate_effect)
open RegExpMatch (Site Literal)
open RegExpMatch.SpeciesFlow (Handler Handles startWith register direct Returned returned_iff)
open RegExpMatchAll (Matcher)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringFlags.FlagFlow (definePlan define_effect)
open RegExpFlags (Flag)
open RegExpCoercion.CoerceFlow (native native_iff)
open RegExpMatchError.ErrorFlow (expect expect_iff)
variable {p : Program} {site : Site Return} {h t : World} {i : ObjectId}
  {f : Flag} {q : RegExpMatchAll.Result}

def build (x : Return) : Plan Matcher :=
  (RegExpContext.ContextFlow.allocate x.literal.flags).bind fun j =>
  (definePlan j x.flag.key (.getter .error)).bind fun _ =>
    .done ⟨j,some x.literal.pattern.source,some x.literal.flags⟩

def callback : Handler Return := fun x _ _ => .read fun h =>
  (isolate ⟨h,{}⟩ (build x)).bind fun pair => .write pair.2.heap (.done (.normal pair.1))

theorem handles : Handles callback construct := by
  intro x self args h out t
  rw [Flow.Linear.runs_iff]
  suffices effect (callback x self args) h = construct x h self args by rw [this]
  rw [callback,effect,sequence,Flow.Linear.isolate_eq,build,sequence,allocate_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,define_effect]
  dsimp only [construct,allocate]
  generalize StringFlags.define _ _ _ _ = seen
  cases seen <;> rfl

theorem postcondition {x self args out}
    (seen : Runs machine (callback x self args) h out t) :
    ∃ j r u, allocate x h = (j,r) ∧ h.node j = none ∧ r.heap.node j = some StringFlags.literal ∧
      StringFlags.original r.scope j = some x.literal.flags ∧
      StringFlags.Defined r j x.flag.key (.getter .error) u ∧
      (out,t) = (Completion.normal (Matcher.mk j (some x.literal.pattern.source)
        (some x.literal.flags)),u.heap) :=
  returned ((handles x self args).mp seen)

end JsProof.Test262.RegExpMatchPoison.PoisonFlow
