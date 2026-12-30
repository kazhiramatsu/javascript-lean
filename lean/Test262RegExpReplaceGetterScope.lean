import Test262RegExpReplaceGetterLookup

/-! A single immediate invocation has no observable this or argument
reads. The hoisted function is instantiated before the var initializers,
and its formal parameter is disjoint from the captured names. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpReplaceGetter
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpRecompile (method optional allocate allocated Allocated original scope)
open RegExpCallback (Action install)
open RegExpReplace (parameters functional Rendered Extracted Scanned unboxed)
open RegExpSubstitution (budget Applied applyCall applied_iff)
open RegExpLiveCursor (place Placed placed save Saved saved)
open RegExpProtocol (Kind)
open RegExpClosures (localVar write read_back)
open RegExpReplaceCompile (Edit Receiver Edited edit edited Implements Effect fnObject initial send Sent sent)

structure Program where
  names : Names
  pattern : Text
  label : Text
  edit : Edit
  subject : Text
  expected : Text
  deriving Lean.ToExpr

def enter (n : Names) :=
  let (outer,h) := initial.allocate fnObject
  let (fn,t) := h.allocate fnObject
  (outer,fn,write t n.functionName (.object fn))

def Entered (n : Names) (outer fn : ObjectId) (t : World) :=
  ∃ h u, initial.allocate fnObject = (outer,h) ∧ initial.node outer = none ∧
    h.allocate fnObject = (fn,u) ∧ h.node fn = none ∧
    t = write u n.functionName (.object fn) ∧ localVar t n.functionName = some (.object fn)

theorem entered (ok : enter n = (outer,fn,t)) : Entered n outer fn t := by
  unfold enter at ok
  cases ok
  exact ⟨_,_,rfl,initial.allocate_fresh fnObject,rfl,
    (initial.allocate fnObject).2.allocate_fresh fnObject,rfl,read_back _ _ _⟩

def table (p : Program) (h : World) : Getter × World :=
  let (i,u) := h.allocate (proto 0)
  let (f,w) := u.allocate fnObject
  let g : Getter := ⟨p.names,p.edit,i,f⟩
  let t := w.setNode i ((proto 0).put (.string p.label) g.property)
  (g,write t p.names.table (.object i))

def Table (p : Program) (h : World) (g : Getter) (u : World) :=
  ∃ v w t, h.allocate (proto 0) = (g.owner,v) ∧ h.node g.owner = none ∧
    v.allocate fnObject = (g.method,w) ∧ v.node g.method = none ∧
    g.names = p.names ∧ g.edit = p.edit ∧
    t = w.setNode g.owner ((proto 0).put (.string p.label) g.property) ∧
    u = write t p.names.table (.object g.owner) ∧
    localVar u p.names.table = some (.object g.owner)

theorem prepared (ok : table p h = (g,u)) : Table p h g u := by
  unfold table at ok
  cases ok
  exact ⟨_,_,_,rfl,h.allocate_fresh (proto 0),rfl,
    (h.allocate (proto 0)).2.allocate_fresh fnObject,rfl,rfl,rfl,rfl,read_back _ _ _⟩

structure Scope where
  receiver : Receiver
  getter : Getter
  fn : ObjectId
  heap : World
  slots : RegExpReplaceCompile.Slots

def start (p : Program) : Option Scope := do
  let (_,fn,h) := enter p.names
  let (i,m) ← allocate ⟨h,fun _ => none⟩ false ⟨p.pattern,[103]⟩
  let some ⟨s,f,.units rule⟩ := m.slots i | none
  let (g,t) := table p (write m.heap p.names.receiver (.object i))
  return ⟨⟨i,s,f,rule⟩,g,fn,t,m.slots⟩

def Started (p : Program) (c : Scope) :=
  ∃ outer h m, Entered p.names outer c.fn h ∧
    Allocated ⟨h,fun _ => none⟩ false ⟨p.pattern,[103]⟩ c.receiver.id m ∧
    c.slots = m.slots ∧ c.slots c.receiver.id = some c.receiver.prior ∧
    Table p (write m.heap p.names.receiver (.object c.receiver.id)) c.getter c.heap

theorem started (ok : start p = some c) : Started p c := by
  unfold start at ok
  obtain ⟨⟨i,m⟩,init,tail⟩ := Assign.bind_some_iff.mp ok
  dsimp only at tail
  split at tail
  next s f rule brand =>
    cases tail
    exact ⟨_,_,m,entered rfl,allocated init,rfl,brand,prepared rfl⟩
  next => cases tail

end JsProof.Test262.RegExpReplaceGetter
