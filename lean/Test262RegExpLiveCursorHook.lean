import Test262RegExpLiveCursorRealm

/-! The captured valueOf method invokes compile and can then
assign another lastIndex. The value it returns for ToLength is
separate from both the reset and the optional later assignment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLiveCursor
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
open RegExpRecompile (Invoked optional method position Positioned positioned)
open Objects.RegExpRecompile (Compiled reset reset_write)
open RegExpMatchReject (put written)

structure Body where
  pattern : Text
  flags : Option Text
  store : Option Nat
  result : Nat
  deriving Lean.ToExpr

structure Hook where
  name : String
  id : ObjectId
  obj : ObjectId
  fn : ObjectId
  body : Body

def literal (j : ObjectId) := (proto 0).put Conversion.valueOfKey (.fresh (.object j))

def install (name : String) (i : ObjectId) (b : Body) (m : Machine) :
    Option (Hook × Machine) := do
  if (RegExpBirth.lookup name i).check m.heap then
    let (a,t) := m.heap.allocate (proto 0)
    let (j,u) := t.allocate (proto functionPrototype)
    let h ← put (u.setNode a (literal j)) i lastKey (.object a)
    return (⟨name,i,a,j,b⟩,{m with heap := h})
  else none

def Installed (name : String) (i : ObjectId) (b : Body) (m : Machine)
    (x : Hook) (a : Machine) :=
  (RegExpBirth.lookup name i).Read m.heap ∧ x.name = name ∧ x.id = i ∧ x.body = b ∧
  ∃ t u, m.heap.allocate (proto 0) = (x.obj,t) ∧
    t.allocate (proto functionPrototype) = (x.fn,u) ∧ m.heap.node x.obj = none ∧
    t.node x.fn = none ∧ x.obj ≠ x.fn ∧ a.slots = m.slots ∧
    Objects.Set StringScripts.getter (u.setNode x.obj (literal x.fn)) i lastKey (.object x.obj) (.object i) 3
      (.normal true,a.heap)

theorem installed (ok : install name i b m = some (x,a)) : Installed name i b m x a := by
  unfold install at ok
  split at ok
  next seen =>
    dsimp only at ok
    obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    refine ⟨Lookup.read seen,rfl,rfl,rfl,_,_,rfl,rfl,m.heap.allocate_fresh (proto 0),
      (m.heap.allocate (proto 0)).2.allocate_fresh (proto functionPrototype),?_,rfl,written hit⟩
    intro eq
    have existing := m.heap.node_allocate (proto 0)
    have fresh := (m.heap.allocate (proto 0)).2.allocate_fresh (proto functionPrototype)
    change (m.heap.allocate (proto 0)).1 =
      ((m.heap.allocate (proto 0)).2.allocate (proto functionPrototype)).1 at eq
    rw [eq,fresh] at existing
    cases existing
  next => cases ok

def invoke (x : Hook) (m : Machine) : Option Machine := do
  if (RegExpBirth.lookup x.name x.id).check m.heap && (method x.id).check m.heap then
    let _ ← m.slots x.id
    let o ← m.heap.node x.id
    let some (.data _ true false false) := o.own lastKey | none
    let s := x.body.pattern
    let f := x.body.flags.getD []
    let some (.valid rule) := runtime.classify s f | none
    return m.install x.id ⟨s,f,rule⟩ (m.heap.setNode x.id (reset o))
  else none

structure Called (x : Hook) (m t : Machine) : Prop where
  actual : Invoked m x.name x.id (.text x.body.pattern) x.body.flags .normal t
  reset : ∃ o v, m.heap.node x.id = some o ∧
    o.own lastKey = some (.data v true false false) ∧
    t.heap = m.heap.setNode x.id (Objects.RegExpRecompile.reset o)
  current : ∃ rule, RegExpRecompile.language.compile x.body.pattern
    (x.body.flags.getD []) = some rule ∧
    t.slots x.id = some ⟨x.body.pattern,x.body.flags.getD [],rule⟩
  frame : ∀ j, j ≠ x.id → t.slots j = m.slots j

theorem called (ok : invoke x m = some t) : Called x m t := by
  unfold invoke at ok
  split at ok
  next yes =>
    obtain ⟨lhs,rhs⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨old,slot,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp tail
    split at rest
    next v own =>
      dsimp only at rest
      split at rest
      next code valid =>
        cases rest
        have brand : Objects.RegExpRecompile.require m (.object x.id) = some x.id := by
          rw [Objects.RegExpRecompile.require,slot]; rfl
        have f₂ : Objects.RegExpRecompile.input runtime m (optional x.body.flags) =
            some (.normal (x.body.flags.getD []),m) := by cases x.body.flags <;> rfl
        refine ⟨⟨.nil,Lookup.read lhs,Lookup.read rhs,_,_,.text,?_⟩,
          ⟨o,v,node,own,rfl⟩,⟨code,RegExpRecompile.valid valid,
            Objects.RegExpRecompile.here _ _ _ _⟩,
          fun _ ne => Objects.RegExpRecompile.other _ _ _ ne⟩
        exact .branded brand (.convert rfl (.normal rfl (.normal f₂
          (.valid valid ⟨_,_,reset_write runtime.call node own,rfl⟩))))
      next => cases rest
    next => cases rest
  next => cases ok

def action (x : Hook) (m : Machine) : Option Machine := do
  let t ← invoke x m
  match x.body.store with
  | none => some t
  | some n => if (RegExpBirth.lookup x.name x.id).check t.heap then position t x.id n else none

def Acted (x : Hook) (m t : Machine) :=
  ∃ u, Called x m u ∧ t.slots = u.slots ∧
    match x.body.store with
    | none => t = u
    | some n => (RegExpBirth.lookup x.name x.id).Read u.heap ∧ Positioned u x.id n t

theorem acted (ok : action x m = some t) : Acted x m t := by
  unfold action at ok
  obtain ⟨u,hit,tail⟩ := Assign.bind_some_iff.mp ok
  refine ⟨u,called hit,?_⟩
  cases h : x.body.store with
  | none => rw [h] at tail; cases tail; exact ⟨rfl,rfl⟩
  | some n =>
    rw [h] at tail
    dsimp only at tail
    split at tail
    next yes =>
      have set := positioned tail
      exact ⟨set.2,Lookup.read yes,set⟩
    next => cases tail

end JsProof.Test262.RegExpLiveCursor
