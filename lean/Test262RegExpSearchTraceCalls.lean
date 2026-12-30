import Test262RegExpSearchTraceRows

/-! The setter checks the *current* counter. The call increments the
binding after reading the result-array reference and before Get on that
array. Only a normal completion can certify a passing assertion. -/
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

def readCursor (p : Header) (s : Site) (h : World) :
    Option (Objects.Value × World) := do
  let t ← record h p.names.log p.getIndex
  return (← current p t p.names.cursors s.cursors,t)

theorem read_cursor (ok : readCursor p s h = some (v,t)) :
    Recorded h p.names.log p.getIndex t ∧ Current p t p.names.cursors s.cursors v := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  cases d
  exact ⟨recorded a,current_ok c⟩

def writeCursor (p : Header) (s : Site) (h : World) (arg : Objects.Value) :
    Option (Objects.Value × World) := do
  let t ← record h p.names.log p.setIndex
  let wanted ← current p t p.names.expected s.expected
  guard (decide (arg = wanted))
  return (.primitive .undef,t)

theorem write_cursor (ok : writeCursor p s h arg = some (v,t)) :
    Recorded h p.names.log p.setIndex t ∧ Current p t p.names.expected s.expected arg ∧
    v = .primitive .undef := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨wanted,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
  cases f
  have eq : arg = wanted := of_decide_eq_true (GeneratorMeta.guarded e)
  rw [eq]
  exact ⟨recorded a,current_ok c,rfl⟩

def readExec (p : Header) (s : Site) (h : World) :
    Option (Objects.Value × World) := do
  let t ← record h p.names.log p.getExec
  guard (decide (s.method = t.nodes.length))
  return (.object s.method,(t.allocate fn).2)

theorem read_exec (ok : readExec p s h = some (v,u)) :
    ∃ t, Recorded h p.names.log p.getExec t ∧ t.node s.method = none ∧
      t.allocate fn = (s.method,u) ∧ v = .object s.method := by
  obtain ⟨state,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp b
  cases f
  refine ⟨_,recorded a,?_⟩
  have eq : s.method = state.nodes.length := of_decide_eq_true (GeneratorMeta.guarded e)
  rw [eq]
  exact ⟨Heap.allocate_fresh _ fn,rfl,rfl⟩

def access (p : Header) (s : Site) : Calls State := fun f recv args h =>
  if recv = .object s.receiver ∧ args = [] then
    if f = s.receiver+1 then invoke h (readCursor p s h)
    else if f = s.receiver+3 then invoke h (readExec p s h)
    else (.typeError,h)
  else (.typeError,h)

def write (p : Header) (s : Site) : Calls State := fun f recv args h =>
  if f = s.receiver+2 ∧ recv = .object s.receiver then
    match args with
    | [arg] => invoke h (writeCursor p s h arg)
    | _ => (.typeError,h)
  else (.typeError,h)

theorem accessed (ok : access p s f recv args h = (.normal v,t)) :
    recv = .object s.receiver ∧ args = [] ∧
      ((f = s.receiver+1 ∧ readCursor p s h = some (v,t)) ∨
       (f = s.receiver+3 ∧ readExec p s h = some (v,t))) := by
  unfold access at ok
  split at ok
  next yes =>
    refine ⟨yes.1,yes.2,?_⟩
    split at ok
    next a => exact .inl ⟨a,invoked ok⟩
    next =>
      split at ok
      next a => exact .inr ⟨a,invoked ok⟩
      next => cases ok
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

def runExec (p : Header) (s : Site) (h : World) (arg : Objects.Value) :
    Option (Outcome State Objects.Value) := do
  let t ← record h p.names.log p.callExec
  guard <| resolve t [binding p.names.subject arg,global p.names.results s.results,
    binding p.names.counter (number 0)]
  let u ← place t p.names.counter (number 1)
  return (.normal (← atIndex u s.results 0),u)

def RanExec (p : Header) (s : Site) (h : World) (arg : Objects.Value)
    (out : Outcome State Objects.Value) :=
  ∃ t u v, Recorded h p.names.log p.callExec t ∧
    Resolved t [binding p.names.subject arg,global p.names.results s.results,
      binding p.names.counter (number 0)] ∧
    RegExpFactory.Incremented 0 ∧ Placed t p.names.counter (number 1) u ∧
    Get getter u s.results (Assign.indexKey 0) (.object s.results) 3 (.normal v,u) ∧
    out = (.normal v,u)

theorem ran_exec (ok : runExec p s h arg = some out) : RanExec p s h arg out := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
  obtain ⟨_,g,j⟩ := Assign.bind_some_iff.mp f
  cases j
  exact ⟨_,_,_,recorded a,resolved (GeneratorMeta.guarded c),RegExpFactory.incremented (by decide),placed e,at_index g,rfl⟩

def call (p : Header) (s : Site) (h : World) (f recv : Objects.Value)
    (args : List Objects.Value) : Option (Outcome State Objects.Value) :=
  if f = .object s.method ∧ recv = .object s.receiver then
    match args with
    | [arg] => runExec p s h arg
    | _ => none
  else none

theorem called (ok : call p s h f recv args = some out) :
    f = .object s.method ∧ recv = .object s.receiver ∧
    ∃ arg, args = [arg] ∧ RanExec p s h arg out := by
  unfold call at ok
  split at ok
  next yes =>
    split at ok
    next => exact ⟨yes.1,yes.2,_,rfl,ran_exec ok⟩
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpSearchTrace
