import Test262RegExpMatchEventsRealm

/-! Reset, per-row overrides and live counter reads. In particular
the getter reads the postincremented binding on empty matches. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpMatchEvents
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpSearchTrace (record Recorded recorded invoke invoked)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open RegExpExec (lastKey execKey)
open RegExpSearchTrace (atIndex at_index)

abbrev Changes := List (String × Objects.Value)

def update : World → Changes → Option World
  | h,[] => some h
  | h,(name,v)::xs => do update (← place h name v) xs

inductive Updated : World → Changes → World → Prop where
  | done : Updated h [] h
  | write : Placed h name v t → Updated t xs u → Updated h ((name,v)::xs) u

theorem updated (ok : update h xs = some t) : Updated h xs t := by
  induction xs generalizing h with
  | nil => cases ok;exact .done
  | cons a xs ih =>
    cases a
    obtain ⟨_,one,more⟩ := Assign.bind_some_iff.mp ok
    exact .write (placed one) (ih more)

def changes (p : Header) (x : Data) : Changes :=
  [(p.names.counter,number 0),(p.names.log,text []),
   (p.names.subject,text p.core.subject),(p.globalVar,flag true),
   (p.unicodeVar,flag false),(p.enabled,flag true)] ++
    (x.globalVar.map (fun b => (p.globalVar,flag b))).toList ++
    (x.unicodeVar.map (fun b => (p.unicodeVar,flag b))).toList ++
    (x.subject.map (fun s => (p.names.subject,text s))).toList

def reset (p : Header) (x : Data) (h : World) : Option World := do
  guard ((here p.names.reset resetId).check h)
  update h (changes p x)

def Reset (p : Header) (x : Data) (h t : World) :=
  (here p.names.reset resetId).Read h ∧ Updated h (changes p x) t

theorem reset_ok (ok : reset p x h = some t) : Reset p x h t := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  exact ⟨Lookup.read (GeneratorMeta.guarded a),updated b⟩

def enabled (h : World) (name : String) : Option Bool :=
  if (binding name (flag true)).check h then some true
  else if (binding name (flag false)).check h then some false
  else none

theorem enabled_ok (ok : enabled h name = some b) : (binding name (flag b)).Read h := by
  unfold enabled at ok
  split at ok
  next a => cases ok;exact Lookup.read a
  next =>
    split at ok
    next a => cases ok;exact Lookup.read a
    next => cases ok

def position (h : World) (name : String) : Option Nat := do
  let (.primitive (.number x),_) ← StringMutation.read h globalId (key name) | none
  let n ← Arrays.asLength x
  guard (decide (n < 8) && (binding name (number n)).check h)
  return n

theorem positioned (ok : position h name = some n) :
    n < 8 ∧ (binding name (number n)).Read h := by
  obtain ⟨_,_,b⟩ := Assign.bind_some_iff.mp ok
  split at b
  next =>
    obtain ⟨_,_,d⟩ := Assign.bind_some_iff.mp b
    obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
    cases f
    obtain ⟨small,read⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded e)
    exact ⟨of_decide_eq_true small,Lookup.read read⟩
  next => cases b

def current (p : Header) (h : World) (name : String) (i : ObjectId) :
    Option Objects.Value := do
  guard ((here name i).check h)
  atIndex h i (← position h p.names.counter)

def Current (p : Header) (h : World) (name : String) (i : ObjectId) (v : Objects.Value) :=
  (here name i).Read h ∧ ∃ n, (binding p.names.counter (number n)).Read h ∧
    Get getter h i (Assign.indexKey n) (.object i) 3 (.normal v,h)

theorem current_ok (ok : current p h name i = some v) : Current p h name i v := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  exact ⟨Lookup.read (GeneratorMeta.guarded a),_,(positioned c).2,at_index d⟩

end JsProof.Test262.RegExpMatchEvents
