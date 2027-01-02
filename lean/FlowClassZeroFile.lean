import FlowClassZeroResult

/-! The resolved exec path and all script observations agree for every admitted script and both modes. -/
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
open RegExpArray.ArrayFlow (create create_effect)
open RegExpProtocol.ProtocolFlow (observe observe_iff inspected)

theorem complete_iff : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨w,seen⟩
    obtain ⟨c,h,u,out,made,built,pathFound,called,tested⟩ := trace_iff.mp seen
    unfold Verified
    rw [made]
    exact ⟨u,out,w,built,pathFound,dynamic (fresh (entry_iff.mpr made)).1,called,tested⟩
  intro ok
  unfold Verified at ok
  generalize made : start p = site at ok
  obtain ⟨c,h⟩ := site
  obtain ⟨u,out,w,built,pathFound,_,called,tested⟩ := ok
  exact ⟨w,trace_iff.mpr ⟨c,h,u,out,made,built,pathFound,called,tested⟩⟩

theorem unique (x : Trace p h) (y : Trace p t) : h = t :=
  Option.some.inj ((ran_iff.mp x).symm.trans (ran_iff.mp y))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpZero.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpZero.ZeroFlow
