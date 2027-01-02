import FlowClassWordAssign

/-! No other handler, symbol supply or residual heap is possible after the assignment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpWord.BindingFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine isolate expectTrue Confirms)
open RegExpActions.AdvanceFlow (read read_iff)
open RegExpMatch.AccessFlow (load reads)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V fire fires primitive primitive_effect)
open PrimitiveHome (key)
variable {h t : World} {b d : Binding} {a : Argument}

theorem install_iff : Runs machine (install b a) b.realm.heap d t ↔ Replaced b a d ∧ t = d.realm.heap := by
  refine ⟨fun ran => ?_,fun ⟨ok,eq⟩ => by cases eq;exact installed ok⟩
  have canonical := replaced b a
  have same := (Flow.Linear.runs_iff.mp ran).symm.trans (Flow.Linear.runs_iff.mp (installed canonical))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj same)
  exact ⟨canonical,rfl⟩

theorem exact_binding (ok : Replaced b a d) : d = b.argument a :=
  (Prod.mk.inj (Option.some.inj ((Flow.Linear.runs_iff.mp (installed ok)).symm.trans
    (Flow.Linear.runs_iff.mp (installed (replaced b a)))))).1

theorem symbol (ok : Replaced b .symbol d) :
    d.handler = .symbol (13+b.issued) ∧ d.issued = b.issued+1 :=
  ok.fresh rfl

end JsProof.Test262.RegExpWord.BindingFlow
