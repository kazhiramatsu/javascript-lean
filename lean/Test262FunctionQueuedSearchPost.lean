import Test262FunctionQueuedSearchScope

/-! Posting a new search writes the fourth actual to later. It does not fire the newly created event. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionQueuedSearch
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionReturn (Env Frame enter)
open FunctionHeritage (take tight startOf assertion Picked Written project put)

def launch (strict : Bool) (q : Text) (i : ObjectId) : Frame :=
  enter strict ["q","s","n","o"] [boxed q,boxed [],.primitive .null,.object i]

def Posted (h : Store) (expose : Bool) (q : Text) (i : ObjectId) :=
  let (_,t) := h.allocate (event expose q (i+1))
  let (_,u) := t.allocate fn
  let final := posted h expose q
  i = h.nodes.length ∧ h.node i = none ∧ Picked h ac (key "startSearch") 10 ∧
    (∀ strict, (launch strict q i).get "o" = some (Value.object i)) ∧
    Written u globalId (key "later") i final ∧ Picked final globalId (key "later") i ∧
    final.node i = some (event expose q (i+1)) ∧ final.node (i+1) = some fn

def initial (expose : Bool) (q : Text) := posted ready expose q

theorem first_post (expose q) : Posted ready expose q 14 :=
  ⟨rfl,rfl,get_iff.mpr rfl,fun _ => rfl,set_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl⟩

end JsProof.Test262.FunctionQueuedSearch
