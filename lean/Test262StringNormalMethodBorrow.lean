import Test262StringNormalMethodRealm

/-! Evaluate the two literal properties from left to right. The
conversion body returns its own captured text. The method value is
read from String.prototype and installed on the new object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StringNormalMethod
open Objects
open Strings
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open StringNormalize (site)
open StringCalls (ops origin)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open PrimitiveHome (key)
open BoxedBrand (link)

def body (value : Text) : StringScripts.Body :=
  ⟨none,.give (.atom (.datum (.text value)))⟩

def object (j : ObjectId) :=
  (proto 0).put Conversion.toStringKey (.fresh (.object j))

def first (h : World) (s : Text) : World :=
  let (a,u) := h.allocate (proto 0)
  let (j,t) := u.allocate fn
  {(t.setNode a (object j)) with extra.bodies := (j,body s) :: h.extra.bodies}

def arrow (h : World) := (h.allocate (proto 0)).2.nodes.length

theorem arrow_registered (h : World) (s : Text) :
    StringScripts.user (first h s) (arrow h) = some (body s) := by
  change Option.map Prod.snd
    (List.find? (fun p => p.1 == arrow h) ((arrow h,body s)::h.extra.bodies)) = _
  rw [List.find?_cons_of_pos]
  · rfl
  · exact Nat.beq_refl _

theorem borrowed_receiver (h : World) (s : Text) :
    h.node h.nodes.length = none ∧
    (first h s).node h.nodes.length = some (object (arrow h)) ∧
    (object (arrow h)).own Conversion.toStringKey = some (.fresh (.object (arrow h))) ∧
    StringScripts.call (first h s) (.object (arrow h)) (.object h.nodes.length) [] =
      StringScripts.invoke (body s) (first h s) :=
  ⟨h.allocate_fresh (proto 0),
    Heap.node_setNode (Heap.allocate_preserves (h.node_allocate (proto 0)) fn) _,
    Object.own_put _ _ _,StringScripts.user_call (arrow_registered h s) _⟩

def install (h : World) (s : Text) (n : String) : Option World := do
  let f := first h s
  if resolve f path then
    let (.normal method,t) ← site.lookup f (.object origin) | none
    if method = site.value then
      let o ← t.node h.nodes.length
      let obj := o.put site.key (.fresh method)
      return StringCalls.remember n (.object h.nodes.length) (t.setNode h.nodes.length obj)
    else none
  else none

def Installed (h : World) (s : Text) (n : String) (out : World) :=
  ∃ t o, Resolved (first h s) path ∧
    StringMethodLoan.Resolved site (first h s) (.object origin) t ∧
    t.node h.nodes.length = some o ∧
    (o.put site.key (.fresh site.value)).own site.key = some (.fresh site.value) ∧
    out = StringCalls.remember n (.object h.nodes.length)
      (t.setNode h.nodes.length (o.put site.key (.fresh site.value)))

theorem installed (ok : install h s n = some out) : Installed h s n out := by
  unfold install at ok
  dsimp only at ok
  split at ok
  next refs =>
    obtain ⟨_,lookup,tail⟩ := Assign.bind_some_iff.mp ok
    split at tail
    next method t =>
      split at tail
      next same =>
        subst method
        obtain ⟨o,slot,done⟩ := Assign.bind_some_iff.mp tail
        exact ⟨t,o,resolved refs,StringMethodLoan.resolved lookup,slot,Object.own_put _ _ _,
          (Option.some.inj done).symm⟩
      next => cases tail
    next => cases tail
  next => cases ok

def borrow (h : World) (name : String) (s expected : Text) : Option World := do
  let t ← install h s name
  if t.extra.read name = some (.object h.nodes.length) then
    invoke t (.object h.nodes.length) none expected
  else none

def Borrowed (h : World) (name : String) (s expected : Text) (out : World) :=
  ∃ t, Installed h s name t ∧ t.extra.read name = some (.object h.nodes.length) ∧
    Invoked t (.object h.nodes.length) none expected out

theorem borrowed (ok : borrow h name s expected = some out) :
    Borrowed h name s expected out := by
  obtain ⟨t,made,tail⟩ := Assign.bind_some_iff.mp ok
  split at tail
  next found => exact ⟨t,installed made,found,invoked tail⟩
  next => cases tail

end JsProof.Test262.StringNormalMethod
