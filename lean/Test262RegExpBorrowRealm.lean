import Test262RegExpOperand

/-! Project the Object and TypeError prototype chains in the current
realm. An ordinary caught TypeError is reified as a fresh object with
the intrinsic TypeError prototype. No user symbol, constructor or
catch-body mutation can affect this instanceof observation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBorrow
open Objects
open StringScripts (World proto)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open RegExpCursor (Method)

def objectCtor := RegExpOperand.initial.nodes.length
def parentError := objectCtor + 1
def errorProto := parentError + 1
def errorCtor := errorProto + 1

def ctorNode (prototype : ObjectId) :=
  proto functionPrototype [(key "prototype",.data (.object prototype) false false false)]

def initial : World :=
  let root := (RegExpOperand.initial.node globalId).getD {}
  let global := (root.put (key "Object") (BoxedBrand.link objectCtor)).put
    (key "TypeError") (BoxedBrand.link errorCtor)
  let t := RegExpOperand.initial.setNode globalId global
  let u := (t.allocate (ctorNode 0)).2
  let parent := (u.allocate (proto 0)).2
  let w := (parent.allocate (proto parentError)).2
  (w.allocate (ctorNode errorProto)).2

def chain (name : String) (ctor prototype : ObjectId) : List Lookup :=
  [⟨globalId,key name,.object ctor⟩,⟨ctor,key "prototype",.object prototype⟩]

def source (m : Method) :=
  chain "RegExp" StringMatchIterator.ctor StringFlags.prototype ++ [m.lookup StringFlags.prototype]

def base := chain "Object" objectCtor 0
def error := chain "TypeError" errorCtor errorProto
def math : List Lookup := [⟨globalId,key "Math",.object RegExpOperand.mathId⟩]

theorem ready (m : Method) :
    Resolved initial base ∧ Resolved initial error ∧ Resolved initial math ∧
      Resolved initial (source m) := by
  cases m <;> exact ⟨resolved rfl,resolved rfl,resolved rfl,resolved rfl⟩

def catchError (h : World) (answer : Bool) : Option World :=
  let (i,t) := h.allocate (proto errorProto)
  if resolve t error && decide (Lineage.contains t i errorProto = some answer) then some t
  else none

def Caught (h : World) (answer : Bool) (t : World) :=
  ∃ i, h.allocate (proto errorProto) = (i,t) ∧ h.node i = none ∧
    t.node i = some (proto errorProto) ∧ Resolved t error ∧
    (answer = true ↔ Reach t i errorProto)

theorem caught (ok : catchError h answer = some t) : Caught h answer t := by
  unfold catchError at ok
  split at ok
  next i u made =>
    split at ok
    next yes =>
      cases ok
      obtain ⟨path,hit⟩ := Bool.and_eq_true_iff.mp yes
      have fresh := h.allocate_fresh (proto errorProto)
      have node := h.node_allocate (proto errorProto)
      rw [made] at fresh node
      exact ⟨i,made,fresh,node,resolved path,Lineage.contains_iff (of_decide_eq_true hit)⟩
    next => cases ok

theorem catches_real_error (ok : catchError h answer = some t) : answer = true := by
  obtain ⟨i,_,_,node,_,yes⟩ := caught ok
  exact yes.mpr (.edge node rfl)

end JsProof.Test262.RegExpBorrow
