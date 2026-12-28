import Test262RegExpTextCollectSpecies

/-! Resolve the inherited map before allocating the arrow. Each map
creates its own array through ArraySpeciesCreate and reads the selected
field of the actual match object supplied to the callback. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextCollect
open Objects
open Objects.Iteration
open RegExpBorrowedText (Local local_binding)
open StringScripts (World State getter)
open RegExpIterator (functionPrototype)

structure Selector where
  name : String
  index : Bool
  deriving Lean.ToExpr

def Selector.key (p : Selector) := if p.index then RegExpUnit.indexKey else RegExpExec.zeroKey

def arrowNode := GeneratorMeta.fn functionPrototype "" 1

def callable (fn : ObjectId) (h : World) (value : Objects.Value) :=
  decide (value = .object fn ∧ h.node fn = some arrowNode)

def select (source fn : ObjectId) (p : Selector) (h : World) :
    ArrayCallback.Invocation → Option (Outcome State Objects.Value)
  | ⟨callback,.primitive .undef,[.object m,.primitive (.number _),.object owner]⟩ =>
    if callable fn h callback && owner == source then
      Objects.get getter h m p.key (.object m) 3
    else none
  | _ => none

theorem selected (ok : select source fn p h args = some out) :
    ∃ m k, args = ⟨.object fn,.undef,[.object m,.primitive (.number k),.object source]⟩ ∧
      h.node fn = some arrowNode ∧ Local p.name (.object m) ∧
      Get getter h m p.key (.object m) 3 out := by
  unfold select at ok
  split at ok
  next callback m k owner =>
    split at ok
    next yes =>
      obtain ⟨active,equal⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨rfl,live⟩ := of_decide_eq_true active
      have same := Nat.eq_of_beq_eq_true equal
      subst owner
      exact ⟨m,k,rfl,live,local_binding _ _,get_iff.mpr ok⟩
    next => cases ok
  next => cases ok

def mapOps (source fn : ObjectId) (p : Selector) : ArrayCallback.Ops State :=
  ⟨searchOps,callable fn,select source fn p,ArraySpecies.create (species [source]),
    ArrayFrom.arrayDefine⟩

def request (source fn : ObjectId) : ArrayCallback.Request :=
  ⟨.map,.object source,.object fn,none⟩

def project (p : Selector) (budget source : Nat) (h : World) : Option (ObjectId × World) := do
  if (mapSite source).check h then
    let (fn,t) := h.allocate arrowNode
    let (.normal (.object i),u) ←
      ArrayCallback.invoke (mapOps source fn p) t (request source fn) budget | none
    guard (i = t.nodes.length)
    return (i,u)
  else none

def Projected (p : Selector) (source : Nat) (h : World) (i : ObjectId) (u : World) :=
  (mapSite source).Read h ∧ ∃ fn t trace,
    h.allocate arrowNode = (fn,t) ∧ h.node fn = none ∧ t.node fn = some arrowNode ∧
    ArrayCallback.Executes (mapOps source fn p) t (request source fn) trace ∧
    (trace.result,trace.heap) = (.normal (.object i),u) ∧ i = t.nodes.length ∧ t.node i = none

theorem projected (ok : project p n source h = some (i,u)) : Projected p source h i u := by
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

end JsProof.Test262.RegExpTextCollect
