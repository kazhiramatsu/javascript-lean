import FlowClassRegExpStatementCount

/-! Weakening permitted by the earlier Pair relation. Neither this relation
    nor the following statement can rule out a hidden allocation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpStatement.StatementFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch isolate)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V allocate fire fires)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open StringFlags (Realm)
open RegExpModifier (initial createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff)
open RegExpContext.ContextFlow (heapCell Plan)
open Flow.Linear (Cell)
open ReturnFlowComposition (follow follow_eq)

theorem before_absent {h : World} (absent : (h.allocate extra).2.node i = none) :
    h.node i = none := by
  cases old : h.node i with
  | none => rfl
  | some =>
    have same := Heap.allocate_preserves old extra
    rw [absent] at same
    cases same

theorem forget {h : World} (made : Pair (h.allocate extra).2 name ordinary f p u) :
    Pair h name ordinary f p u :=
  ⟨before_absent made.constructorFresh,before_absent made.prototypeFresh,made.distinct,
    made.creation,made.back,made.order,fun i _ old => made.old i _ (Heap.allocate_preserves old extra)⟩

theorem weaken {h : World}
    (alt : Evaluated (h.allocate extra).2 ⟨.functionDecl name,input⟩ i r) :
    Evaluated h ⟨.functionDecl name,input⟩ i r := by
  obtain ⟨_,_,prepared,rx,script,all⟩ := alt
  cases prepared with
  | functionDecl made bound =>
    exact ⟨_,_,.functionDecl (forget made) bound,rx,script,all⟩

theorem shifted_entry {h : World} (ok : Prepared h (.functionDecl name) t)
    (global : h.node globalId = some root) (extra : Object) :
    ∃ u, Runs machine (setup (.functionDecl name)) (h.allocate extra).2 () u := by
  cases ok with
  | functionDecl made bound =>
    obtain ⟨_,_,read,free,ext,_⟩ := bound
    cases Option.some.inj ((made.old _ _ global).symm.trans read)
    have saved := (linked (h.allocate extra).2 name true).old _ _ (Heap.allocate_preserves global extra)
    exact ⟨_,setup_iff.mpr (Flow.ScriptCell.fresh saved free ext)⟩

end JsProof.Test262.RegExpStatement.StatementFlow
