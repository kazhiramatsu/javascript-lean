import Test262RegExpSearchTraceRealm

/-! A present array binding and the current counter determine the
next element. Array holes use ordinary prototype traversal. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpSearchTrace
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpCartesian (loadText loaded)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open RegExpExec (lastKey execKey)

def reset (p : Header) (h : World) : Option World := do
  guard <| resolve h [global p.names.reset resetId]
  let t ← place h p.names.counter (number 0)
  let u ← place t p.names.log (text [])
  place u p.names.subject (text p.subject)

structure Reset (p : Header) (h v : World) : Prop where
  entry : Resolved h [global p.names.reset resetId]
  writes : ∃ t u, Placed h p.names.counter (number 0) t ∧
    Placed t p.names.log (text []) u ∧ Placed u p.names.subject (text p.subject) v

theorem reset_ok (ok : reset p h = some v) : Reset p h v := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
  exact ⟨resolved (GeneratorMeta.guarded a),_,_,placed c,placed e,placed f⟩

def record (h : World) (name : String) (s : Text) : Option World := do
  let old ← loadText h name
  let next ← ArrayJoin.append old s
  place h name (text next)

def Recorded (h : World) (name : String) (s : Text) (u : World) :=
  ∃ old next, (binding name (text old)).Read h ∧ ArrayJoin.append old s = some next ∧
    Placed h name (text next) u

theorem recorded (ok : record h name s = some t) : Recorded h name s t := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  exact ⟨_,_,loaded a,c,placed d⟩

def atIndex (h : World) (i n : Nat) : Option Objects.Value := do
  let (v,_) ← StringMutation.read h i (Assign.indexKey n)
  return v

theorem at_index (ok : atIndex h i n = some v) :
    Get getter h i (Assign.indexKey n) (.object i) 3 (.normal v,h) := by
  obtain ⟨⟨_,_⟩,a,b⟩ := Assign.bind_some_iff.mp ok
  cases b
  rw [RegExpExecReuse.preserved a] at a
  exact StringMutation.read_iff.mp a

def position (h : World) (name : String) : Option Nat :=
  if resolve h [binding name (number 0)] then some 0
  else if resolve h [binding name (number 1)] then some 1
  else none

theorem positioned (ok : position h name = some n) :
    Resolved h [binding name (number n)] := by
  unfold position at ok
  split at ok
  next a => cases ok;exact resolved a
  next =>
    split at ok
    next a => cases ok;exact resolved a
    next => cases ok

def current (p : Header) (h : World) (name : String) (i : ObjectId) :
    Option Objects.Value := do
  guard <| resolve h [global name i]
  atIndex h i (← position h p.names.counter)

def Current (p : Header) (h : World) (name : String) (i : ObjectId) (v : Objects.Value) :=
  Resolved h [global name i] ∧ ∃ n, Resolved h [binding p.names.counter (number n)] ∧
    Get getter h i (Assign.indexKey n) (.object i) 3 (.normal v,h)

theorem current_ok (ok : current p h name i = some v) : Current p h name i v := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  exact ⟨resolved (GeneratorMeta.guarded a),_,positioned c,at_index d⟩

end JsProof.Test262.RegExpSearchTrace
