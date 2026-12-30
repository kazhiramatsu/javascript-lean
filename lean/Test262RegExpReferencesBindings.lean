import Test262RegExpReferencesProperties

/-! All bindings are instantiated before the match. All property values
come from the freshly returned groups object. Assertions read the final
environment after the whole binding pattern has finished. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpReferences
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpMeasured (evaluate Evaluated evaluated)
open PrimitiveHome (key)

open RegExpGroupView (ref Reference reference)

def bindAndRead (expr : RegExpMeasured.Expr) (fields : Fields) : Option World := do
  let names := fields.map Prod.fst
  let e ← RegExpTrack.start initial false names
  let (.object i,h) ← evaluate expr initial | none
  let g ← ref h i false
  let t ← initializeNames h g names e
  guard (observeNames t fields)
  return h

def Bound (expr : RegExpMeasured.Expr) (fields : Fields) (h : World) :=
  ∃ i g, Evaluated expr initial (.object i) h ∧ Reference h i false g ∧
    ∀ strict, ∃ e t, RegExpTrack.Started initial strict false (fields.map Prod.fst) e ∧
      Initialized strict h g (fields.map Prod.fst) e t ∧ Observed strict t fields

theorem bound (ok : bindAndRead expr fs = some h) : Bound expr fs h := by
  obtain ⟨e,scope,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,u⟩,call,rest⟩ := Assign.bind_some_iff.mp more
  cases v with
  | object i =>
    obtain ⟨g,groups,more⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨t,init,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,reads,last⟩ := Assign.bind_some_iff.mp more
    cases last
    exact ⟨i,g,evaluated call,reference groups,fun strict =>
      ⟨e,t,RegExpTrack.started strict scope,initialized strict init,
        observed strict (GeneratorMeta.guarded reads)⟩⟩
  | primitive | symbol => cases rest

end JsProof.Test262.RegExpReferences
