import FlowClassMatchLogResult

/-! All script assertions depend on the same call. Its context, iterator and heap are unique. -/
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

def Complete (p : Program) := ∃ c q t, Trace p c q t

theorem complete_iff : Complete p ↔ Verified p :=
  ⟨fun ⟨c,q,t,ran⟩ => ⟨c,q,t,trace_iff.mp ran⟩,
    fun ⟨c,q,t,seen⟩ => ⟨c,q,t,trace_iff.mpr seen⟩⟩

theorem unique {c' q'} (a : Trace p c q t) (b : Trace p c' q' h) :
    (c,q,t) = (c',q',h) :=
  Option.some.inj ((invoked_iff.mp (trace_iff.mp a).1).symm.trans
    (invoked_iff.mp (trace_iff.mp b).1))

theorem checked_iff : Complete p ↔ check p = true := by
  constructor
  case mpr => exact fun ok => complete_iff.mpr (verified (p := p) ok)
  rintro ⟨c,q,t,run⟩
  obtain ⟨called,seen⟩ := trace_iff.mp run
  delta check
  rw [invoked_iff.mp called]
  exact observation.mpr seen

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (PrefixCountScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpMatchOrder.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpMatchOrder.OrderFlow
