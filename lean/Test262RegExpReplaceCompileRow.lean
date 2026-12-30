import Test262RegExpReplaceCompileProtocol

/-! Primitive pattern and flags force fresh creation on each ordinary
RegExp call. The variable is assigned the new identity before lookup,
and function expression evaluation follows method selection. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpReplaceCompile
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

structure Row where
  pattern : Text
  flags : Text
  direct : Bool
  subject : Text
  change : Edit
  expected : Text
  deriving Lean.ToExpr

def choose (name : String) (r : Row) (h : World) : Option (Receiver × Machine) := do
  let (i,m) ← RegExpLiveCursor.construct name r.pattern r.flags h
  let some ⟨s,f,.units p⟩ := m.slots i | none
  if s = r.pattern ∧ f = r.flags then return (⟨i,s,f,p⟩,m)
  else none

def Chosen (name : String) (r : Row) (h : World) (x : Receiver) (m : Machine) :=
  StringFlags.isRegExp {} h (text r.pattern) = some (.normal false,h) ∧
  RegExpLiveCursor.Constructed name r.pattern r.flags h x.id m ∧
  m.slots x.id = some x.prior ∧ x.pattern = r.pattern ∧ x.flags = r.flags

theorem chosen (ok : choose name r h = some (x,m)) : Chosen name r h x m := by
  unfold choose at ok
  obtain ⟨⟨i,u⟩,made,tail⟩ := Assign.bind_some_iff.mp ok
  dsimp only at tail
  split at tail
  next s f p active =>
    split at tail
    next same =>
      cases tail
      exact ⟨rfl,RegExpLiveCursor.constructed made,active,same⟩
    next => cases tail
  next => cases tail

def lookup (name : String) (x : Receiver) (r : Row) (h : World) : Option World := do
  if r.direct then
    if resolve h (RegExpBirth.lookup name x.id :: Kind.replace.path x.id) then some h else none
  else
    let t ← StringTrim.locate site h (text r.subject)
    if (RegExpBirth.lookup name x.id).check t then some t else none

def Looked (name : String) (x : Receiver) (r : Row) (h t : World) :=
  if r.direct then
    Resolved h (RegExpBirth.lookup name x.id :: Kind.replace.path x.id) ∧ t = h
  else
    StringMethodLoan.Resolved site h (text r.subject) t ∧ (RegExpBirth.lookup name x.id).Read t

theorem looked (ok : lookup name x r h = some t) : Looked name x r h t := by
  unfold lookup at ok
  unfold Looked
  split at ok
  next direct =>
    rw [ite_eq_left direct]
    split at ok
    next hit => cases ok; exact ⟨resolved hit,rfl⟩
    next => cases ok
  next other =>
    rw [ite_eq_right other]
    obtain ⟨_,found,tail⟩ := Assign.bind_some_iff.mp ok
    split at tail
    next hit => cases tail; exact ⟨StringTrim.located found,Lookup.read hit⟩
    next => cases tail

def step (name result : String) (h : World) (r : Row) : Option World := do
  let (x,m) ← choose name r h
  let u ← lookup name x r m.heap
  let (fn,v) := u.allocate fnObject
  let (value,w) ← send x (body x name r.change) fn r.subject v r.direct
  let t ← save result (text value) w
  if value = r.expected then some t else none

def Step (name result : String) (h : World) (r : Row) (t : World) :=
  ∃ x m u fn v w, Chosen name r h x m ∧ Looked name x r m.heap u ∧
    u.allocate fnObject = (fn,v) ∧ u.node fn = none ∧
    Sent x r.change (body x name r.change) (global x name) fn r.subject v r.direct
      r.expected w m.slots ∧ Saved result (text r.expected) w t

theorem stepped (ok : step name result h r = some t) : Step name result h r t := by
  unfold step at ok
  obtain ⟨⟨x,m⟩,entry,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,get,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨⟨v,w⟩,run,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨_,store,done⟩ := Assign.bind_some_iff.mp tail
  split at done
  next eq =>
    cases done
    have init := chosen entry
    subst v
    exact ⟨x,m,u,_,_,w,init,looked get,rfl,u.allocate_fresh fnObject,
      sent (binding _ _ _) init.2.2.1 run,saved store⟩
  next => cases done

end JsProof.Test262.RegExpReplaceCompile
