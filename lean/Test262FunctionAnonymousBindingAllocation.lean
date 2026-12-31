import Test262FunctionAnonymousBindingLexical

/-! Install the dynamic function as an ordinary constructible function with two fresh identities. Expose its own name and the separate root scope. The object projection uses the ordinary FunctionNew prototype roots. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionAnonymousBinding
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionBodyConversion (literal parameter all_arguments parameters)
open AsyncNamedScope (Environment descend named)

def Fresh (h : Store) (label : String) (id : ObjectId) (t : Store) : Prop :=
  FunctionNew.ordinary h label 0 = (id,t) ∧ h.node id = none ∧
  (∀ j o, h.node j = some o → t.node j = some o) ∧
  ∃ obj, t.node id = some obj ∧
      obj.own (key "name") = some (.data (.primitive (.text (ascii label))) false false true)

theorem fresh (h : Store) (label : String) :
    let (id,t) := FunctionNew.ordinary h label 0
    Fresh h label id t := by
  have layout := FunctionNew.pair h label 0
  exact ⟨rfl,layout.2.2.1,layout.2.2.2.2.2.1,_,
    layout.2.2.2.2.1,(FunctionNew.metadata (h.nodes.length+1) label 0 h.nodes.length).2.2.2⟩

theorem separate (e : Scope) (h : Store) (t : Store) {id}
    (make : Fresh h "anonymous" id t) :
    (∃ obj, t.node id = some obj ∧
      obj.own (key "name") = some (.data (.primitive (.text (ascii "anonymous"))) false false true)) ∧
    lookup e id .read = AsyncNamedScope.get e.realm := ⟨make.2.2.2,no_local e id⟩

end JsProof.Test262.FunctionAnonymousBinding
