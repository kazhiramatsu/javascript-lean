import Test262RegExpMatchEventsInit

/-! A flags getter builds text from two independent reads. An exec
getter creates a fresh function every time it is read. The getter
and setter of lastIndex use the current position. -/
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

def readCursor (p : Header) (s : Site) (h : World) :
    Option (Objects.Value × World) := do
  let t ← record h p.names.log p.core.getIndex
  return (← current p t p.names.cursors s.cursors,t)

theorem read_cursor (ok : readCursor p s h = some (v,t)) :
    Recorded h p.names.log p.core.getIndex t ∧ Current p t p.names.cursors s.cursors v := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  cases d
  exact ⟨recorded a,current_ok c⟩

def writeCursor (p : Header) (s : Site) (h : World) (arg : Objects.Value) :
    Option (Objects.Value × World) := do
  let t ← record h p.names.log p.core.setIndex
  let wanted ← current p t p.names.expected s.expected
  guard (decide (arg = wanted))
  return (.primitive .undef,t)

theorem write_cursor (ok : writeCursor p s h arg = some (v,t)) :
    Recorded h p.names.log p.core.setIndex t ∧ Current p t p.names.expected s.expected arg ∧
    v = .primitive .undef := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨wanted,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
  cases f
  have eq : arg = wanted := of_decide_eq_true (GeneratorMeta.guarded e)
  rw [eq]
  exact ⟨recorded a,current_ok c,rfl⟩


def flagText (g u : Bool) : Text := (if g then [103] else []) ++ if u then [117] else []

def flags (p : Header) (h : World) : Option (Objects.Value × World) := do
  let t ← record h p.names.log p.getFlags
  let g ← enabled t p.globalVar
  let u ← enabled t p.unicodeVar
  return (text (flagText g u),t)

theorem flags_read (ok : flags p h = some (v,t)) :
    Recorded h p.names.log p.getFlags t ∧ ∃ g u,
      (binding p.globalVar (flag g)).Read t ∧ (binding p.unicodeVar (flag u)).Read t ∧
      v = text (flagText g u) := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
  cases f
  exact ⟨recorded a,_,_,enabled_ok c,enabled_ok e,rfl⟩

def readExec (p : Header) (h : World) : Option (Objects.Value × World) := do
  let t ← record h p.names.log p.core.getExec
  return (.object t.nodes.length,(t.allocate fn).2)

def latest (h : World) : Objects.Value := .object (h.nodes.length - 1)

theorem read_exec (ok : readExec p h = some (v,u)) :
    ∃ t i, Recorded h p.names.log p.core.getExec t ∧ t.node i = none ∧
      t.allocate fn = (i,u) ∧ v = .object i ∧ v = latest u := by
  obtain ⟨t,a,b⟩ := Assign.bind_some_iff.mp ok
  cases b
  refine ⟨_,_,recorded a,t.allocate_fresh fn,rfl,rfl,?_⟩
  simp only [latest,Heap.allocate,List.length_append,List.length_cons,List.length_nil]
  rfl

def other (p : Header) (h : World) (label : Text) : Option (Objects.Value × World) := do
  return (.undef,← record h p.names.log label)

def access (p : Header) (s : Site) : Calls State := fun f recv args h =>
  if recv = .object s.receiver ∧ args = [] then
    if f = s.receiver+1 then invoke h (readCursor p s h)
    else if f = s.receiver+3 then invoke h (readExec p h)
    else if f = s.receiver+4 then invoke h (flags p h)
    else if f = s.receiver+5 then invoke h (other p h p.getGlobal)
    else if f = s.receiver+6 then invoke h (other p h p.getUnicode)
    else (.typeError,h)
  else (.typeError,h)

def write (p : Header) (s : Site) : Calls State := fun f recv args h =>
  if f = s.receiver+2 ∧ recv = .object s.receiver then
    match args with
    | [arg] => invoke h (writeCursor p s h arg)
    | _ => (.typeError,h)
  else (.typeError,h)


theorem flags_accessed (ok : access p s (s.receiver+4) recv args h = (.normal v,t)) :
    recv = .object s.receiver ∧ args = [] ∧ flags p h = some (v,t) := by
  unfold access at ok
  split at ok
  next yes =>
    rw [ite_eq_right (show s.receiver+4 ≠ s.receiver+1 from fun e =>
          (by decide : 4 ≠ 1) (Nat.add_left_cancel e)),
        ite_eq_right (show s.receiver+4 ≠ s.receiver+3 from fun e =>
          (by decide : 4 ≠ 3) (Nat.add_left_cancel e)),ite_eq_left rfl] at ok
    exact ⟨yes.1,yes.2,invoked ok⟩
  next => cases ok

theorem written (ok : write p s f recv args h = (.normal v,t)) :
    f = s.receiver+2 ∧ recv = .object s.receiver ∧
      ∃ arg, args = [arg] ∧ writeCursor p s h arg = some (v,t) := by
  unfold write at ok
  split at ok
  next yes =>
    split at ok
    next => exact ⟨yes.1,yes.2,_,rfl,invoked ok⟩
    next => cases ok
  next => cases ok


end JsProof.Test262.RegExpMatchEvents
