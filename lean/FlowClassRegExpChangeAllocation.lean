import FlowClassRegExpChangeEntry

/-! Recover allocation in an observationally equal memory. The table is
    updated at a single index, preserving every other observed slot. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpRecompile.ChangeFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine Cell effect sequence fetch isolate expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts (State World getter)
open StringScripts.StringFlow (Code V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpSetSite (Literal)
open RegExpSetSite.SiteFlow (createPlan create_iff reconstruct)
open RegExpMatch.AccessFlow (check_effect checked path path_effect resolves)
open Objects.RegExpRecompile (Exit)
variable {m n t : Machine}

theorem allocate_again (eq : Same m n) {ctor x i} (made : Allocated m ctor x i t) :
    ∃ u, allocate n ctor x = some (i,u) ∧ Same t u := by
  have outer : (!ctor || RegExpModifier.ctorName.check n.heap) = true := by
    rw [← eq.heap]
    cases ctor
    · rfl
    exact checked.mpr (made.intrinsic rfl)
  obtain ⟨p,r,enter,final,here⟩ := made.enters
  have sameRealm : realm n = realm m := by rw [realm,realm,eq.heap]
  have hit : RegExpSetSite.createRx language (realm m) x =
      some (p,i,⟨r.heap,RegExpModifier.ModifierFlow.scopeAfter {} i x.flags⟩) :=
    reconstruct enter {}
  refine ⟨n.install i ⟨x.pattern,x.flags,p⟩ r.heap,?_,final,?_⟩
  · rw [allocate,ite_eq_left outer,sameRealm,hit]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [← eq.slot,made.fresh]
    rfl
  intro j
  by_cases own : j = i
  · subst j;rw [here,Objects.RegExpRecompile.here]
  rw [made.keep _ own,Objects.RegExpRecompile.other _ _ _ own,eq.slot]

theorem build_again (eq : Same m n) {ctor x i} (made : Allocated m ctor x i t) :
    ∃ u, Runs machine (build ctor x) n i u ∧ Same t u := by
  obtain ⟨u,ran,last⟩ := allocate_again eq made
  exact ⟨u,build_iff.mpr ran,last⟩

end JsProof.Test262.RegExpRecompile.ChangeFlow
