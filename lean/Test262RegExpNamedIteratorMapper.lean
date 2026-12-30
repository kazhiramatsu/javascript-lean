import Test262RegExpNamedIteratorRealm

/-! A fresh arrow closes over the current argument on each map call.
Pairs with the empty binding name are private records for these closure
slots. No legal identifier can resolve to these records. -/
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
open StringScripts (Binding)
open RegExpBorrowedText (Local local_binding)
open RegExpTextCollect (arrowNode callable searchOps species)

def closed (id : ObjectId) : List Binding → Option ObjectId
  | ⟨"",.object j,true⟩ :: ⟨"",.object m,false⟩ :: tail =>
    if id = j then some m else closed id tail
  | _ => none

def capture (h : World) (m : ObjectId) : World :=
  let (i,t) := h.allocate arrowNode
  { t with extra.locals :=
    ⟨"",.object i,true⟩ :: ⟨"",.object m,false⟩ :: t.extra.locals }

theorem latest (h : World) (m : ObjectId) :
    closed h.nodes.length (capture h m).extra.locals = some m := by
  change (if h.nodes.length = h.nodes.length then some m
    else closed h.nodes.length h.extra.locals) = _
  exact ite_eq_left rfl

theorem prior (h : World) (m i : ObjectId) (ne : i ≠ h.nodes.length) :
    closed i (capture h m).extra.locals = closed i h.extra.locals := by
  change (if i = h.nodes.length then some m else closed i h.extra.locals) = _
  exact ite_eq_right ne

def allocate (source fn : ObjectId) (h : World) :
    ArrayCallback.Invocation → Option (Outcome State Objects.Value)
  | ⟨callback,.primitive .undef,[.object m,.primitive (.number _),.object owner]⟩ =>
    if callable fn h callback && owner == source then
      some (.normal (.object h.nodes.length),capture h m)
    else none
  | _ => none

theorem allocated (n : Names) (ok : allocate source fn h args = some out) :
    ∃ m k, args = ⟨.object fn,.undef,[.object m,.primitive (.number k),.object source]⟩ ∧
      h.node fn = some arrowNode ∧ Local n.captured (.object m) ∧
      out = (.normal (.object h.nodes.length),capture h m) ∧
      h.node h.nodes.length = none ∧ out.2.node h.nodes.length = some arrowNode ∧
      closed h.nodes.length out.2.extra.locals = some m := by
  unfold allocate at ok
  split at ok
  next callback m k owner =>
    split at ok
    next yes =>
      obtain ⟨active,equal⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨rfl,live⟩ := of_decide_eq_true active
      have same := Nat.eq_of_beq_eq_true equal
      subst owner
      cases ok
      exact ⟨m,k,rfl,live,local_binding _ _,rfl,h.allocate_fresh arrowNode,
        h.node_allocate arrowNode,latest h m⟩
    next => cases ok
  next => cases ok

def mapOps (source fn : ObjectId) : ArrayCallback.Ops State :=
  ⟨searchOps,callable fn,allocate source fn,ArraySpecies.create (species [source]),
    ArrayFrom.arrayDefine⟩

end JsProof.Test262.RegExpNamedIterator
