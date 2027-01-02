import FlowClassMatchLogGet

/-! Dispatch the two user getters by identity and retain all native accesses for the selected scope. -/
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

def handler (c : Context) (x : Actions) : Flow.OrdinaryAccess.Dispatcher State Empty Empty :=
  fun fn recv args =>
    if fn = c.matching then matchRead c x
    else if fn = c.flags then flagsRead c x
    else native c.scope fn recv args

theorem handles (c x) :
    Flow.OrdinaryAccess.Dispatches machine (handler c x) (getter c x) := by
  intro fn recv args h out t
  dsimp only [handler,getter]
  by_cases a : fn = c.matching
  · rw [ite_eq_left a,ite_eq_left a,Flow.Linear.runs_iff,match_effect]
  rw [ite_eq_right a,ite_eq_right a]
  by_cases b : fn = c.flags
  · rw [ite_eq_left b,ite_eq_left b,Flow.Linear.runs_iff,flags_effect]
  rw [ite_eq_right b,ite_eq_right b]
  exact native_iff _ fn recv args

def lookup (c : Context) (x : Actions) := Flow.FlagSchedule.access (handler c x) StringFlags.accessor 3

theorem lookup_iff (c x i k) :
    Implements machine (lookup c x i k) (fun h => read c x h i k) :=
  Flow.FlagSchedule.access_iff (handles c x) StringFlags.accessor 3 i k

end JsProof.Test262.RegExpMatchOrder.OrderFlow
