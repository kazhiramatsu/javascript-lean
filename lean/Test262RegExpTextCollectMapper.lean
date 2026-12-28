import Test262RegExpTextCollectDispatch

/-! In this variant the mapping arrow is a second argument of Array.from.
Its invocation receives two arguments, with no third array parameter.
The mapper is allocated after obtaining the iterator object and before
Array.from captures next. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextCollect.Direct
open Objects
open Objects.Iteration
open RegExpBorrowedText (Literal Local local_binding)
open StringScripts (World State getter)
open RegExpTextClone (Active)
open RegExpMatch (resolve Resolved resolved)
open RegExpIterator (nextId)

def mapper (p : Selector) (h : World) : Objects.Value → List Objects.Value → Outcome State Objects.Value
  | .primitive .undef,[.object m,.primitive (.number _)] =>
    (Objects.get getter h m p.key (.object m) 3).getD (.typeError,h)
  | _,_ => (.typeError,h)

theorem mapped (ok : mapper p h self args = (.normal v,t)) :
    ∃ m k, self = .undef ∧ args = [.object m,.primitive (.number k)] ∧
      Local p.name (.object m) ∧ Get getter h m p.key (.object m) 3 (.normal v,t) := by
  unfold mapper at ok
  split at ok
  next m k =>
    cases hit : Objects.get getter h m p.key (.object m) 3 with
    | none => rw [hit] at ok;cases ok
    | some reply =>
      rw [hit] at ok
      cases ok
      exact ⟨m,k,rfl,rfl,local_binding _ _,get_iff.mpr hit⟩
  next => cases ok

def mapHooks (a : Active) (id : ObjectId) (p : Selector) : Assignment.Closing.Hooks State where
  callable h fn := if fn = id then decide (h.node id = some arrowNode) else (hooks a).callable h fn
  call fn self args h := if fn = id then mapper p h self args else call a fn self args h

def mappedOps (a : Active) (id : ObjectId) (p : Selector) :=
  {factory a with hooks := mapHooks a id p}

def mappedContext (a : Active) (id : ObjectId) := {context a with mapper := .object id}

def consume (p : Selector) (a : Active) (h : World) : Option (ObjectId × World) := do
  let (id,w) := h.allocate arrowNode
  if id ≠ nextId ∧ id ≠ identityId then
    let ⟨.complete,.normal (.object i),t⟩ ← ArrayFrom.run (mappedContext a id)
      (mappedOps a id p) (bound a) w .start | none
    return (i,t)
  else none

def Consumed (p : Selector) (a : Active) (h : World) (i : ObjectId) (t : World) :=
  ∃ id w, h.allocate arrowNode = (id,w) ∧ h.node id = none ∧ w.node id = some arrowNode ∧
    id ≠ nextId ∧ id ≠ identityId ∧ ArrayFrom.Runs (mappedContext a id) (mappedOps a id p)
      w .start ⟨.complete,.normal (.object i),t⟩

theorem consumed (ok : consume p a h = some (i,t)) : Consumed p a h i t := by
  unfold consume at ok
  dsimp only at ok
  split at ok
  next valid =>
    obtain ⟨out,run,last⟩ := Assign.bind_some_iff.mp ok
    split at last
    next =>
      cases last
      exact ⟨_,_,rfl,h.allocate_fresh arrowNode,h.node_allocate arrowNode,valid.1,valid.2,
        ArrayFrom.sound run⟩
    next => cases last
  next => cases ok

def direct (s : Values.Text) (p : Selector) (h : World) (r : Literal) :
    Option (ObjectId × World) := do
  if resolve h fromSites then
    let u ← StringTrim.locate stringSite h (text s)
    let (x,w) ← literal r u
    let (a,y) ← enter x s w
    consume p a y
  else none

def Evaluated (s : Values.Text) (p : Selector) (h : World) (r : Literal) (m : ObjectId) (t : World) :=
  Resolved h fromSites ∧ ∃ u x w a y, StringMethodLoan.Resolved stringSite h (text s) u ∧
    Created r u x w ∧ Entered x s w a y ∧ Consumed p a y m t

theorem evaluated (ok : direct s p h r = some (m,t)) : Evaluated s p h r m t := by
  unfold direct at ok
  split at ok
  next found =>
    obtain ⟨u,site,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨x,w⟩,lit,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨⟨a,y⟩,hit,last⟩ := Assign.bind_some_iff.mp tail
    exact ⟨resolved found,u,x,w,a,y,StringTrim.located site,created lit,entered hit,consumed last⟩
  next => cases ok

end JsProof.Test262.RegExpTextCollect.Direct
