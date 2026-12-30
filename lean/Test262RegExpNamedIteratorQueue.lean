import Test262RegExpNamedIteratorMapper

/-! Resolve the inherited method, allocate the outer function, and
construct the validator array through Array.prototype.map. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpNamedIterator
open Objects
open Values (Text Datum)
open StringScripts (World State getter)
open RegExpMatchAll renaming Result → Iterator
open RegExpNamedSeparator (Literal)
open RegExpTemplate (text)
open Objects.Iteration
open RegExpTextCollect (arrowNode request mapSite)

def project (budget source : Nat) (h : World) : Option (ObjectId × World) := do
  if (mapSite source).check h then
    let (fn,t) := h.allocate arrowNode
    let (.normal (.object i),u) ←
      ArrayCallback.invoke (mapOps source fn) t (request source fn) budget | none
    guard (i = t.nodes.length)
    return (i,u)
  else none

def Projected (source : Nat) (h : World) (i : ObjectId) (u : World) :=
  (mapSite source).Read h ∧ ∃ fn t trace,
    h.allocate arrowNode = (fn,t) ∧ h.node fn = none ∧ t.node fn = some arrowNode ∧
    ArrayCallback.Executes (mapOps source fn) t (request source fn) trace ∧
    (trace.result,trace.heap) = (.normal (.object i),u) ∧ i = t.nodes.length ∧ t.node i = none

theorem projected (ok : project n source h = some (i,u)) : Projected source h i u := by
  unfold project at ok
  split at ok
  next found =>
    obtain ⟨out,hit,last⟩ := Assign.bind_some_iff.mp ok
    split at last
    next j w =>
      obtain ⟨_,test,done⟩ := Assign.bind_some_iff.mp last
      cases done
      obtain ⟨trace,run,_,result⟩ := ArrayCallback.invoke_iff.mp hit
      unfold guard at test
      split at test
      next fresh =>
        refine ⟨(mapSite source).read found,_,_,trace,rfl,h.allocate_fresh arrowNode,
          h.node_allocate arrowNode,run,result,fresh,?_⟩
        rw [fresh]
        exact (h.allocate arrowNode).2.allocate_fresh {}
      next => cases test
    next => cases last
  next => cases ok

end JsProof.Test262.RegExpNamedIterator
