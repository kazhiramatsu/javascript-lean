import FlowClassRegExpDenialRun

/-! One trace characterizes both the checker and the original judgment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCompileGuard.GuardFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts.StringFlow (V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolve)
open RegExpMatch.AccessFlow (checked path path_effect resolves)
open RegExpRecompile (Machine methodId initial runtime Expect)
open RegExpRecompile.ChangeFlow (Plan Policy Schedule Session
  read_iff beginScript begin_iff start_again models port respects)
open RegExpCompileAlias.AliasFlow (reserves reserves_iff declared_iff place place_iff placed_iff)
variable {m n t : Machine}

abbrev Trace (p : Program) (t : Machine) := (session p).Trace .checked t

theorem exact_iff {p} : Trace p t ↔ dispatch p = some t := by
  rw [Trace,Session.exact_iff,dispatch,Option.bind_eq_bind,Assign.bind_some_iff]
  exact ⟨fun ⟨i,m,ready,ran⟩ => ⟨(i,m),setup_iff.mp ready,ran⟩,
    fun ⟨⟨_,_⟩,ready,ran⟩ => ⟨_,_,setup_iff.mpr ready,ran⟩⟩

theorem check_iff {p} : (∃ t, Trace p t) ↔ check p = true :=
  Session.checked_iff (s := session p) (dispatch := dispatch p) exact_iff

def Complete (p : Program) := ∃ t, Trace p t

theorem complete_iff {p} : Complete p ↔ Verified p :=
  Session.complete_iff (s := session p)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpCompileGuard.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpCompileGuard.GuardFlow
