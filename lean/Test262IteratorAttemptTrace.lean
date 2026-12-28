import Test262IteratorAttemptBytes

/-!
Index entries are recovered from actual callback invocations. Before
the first push the state represents the original buffer. After that
push every later probe reads the post-attempt state, including the
unchanged buffer when the exception was caught.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAttempt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar load)
open TypedArrayResize (format)
open IteratorResize (Buffer Region owner)
open ArrayCallback (Method Invocation Trail)
open IteratorResizeCallback (State Memory Plan callbackId initial operations)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat)
open Assign (lengthKey indexKey)

open ArrayCallback (Loop Event Progress Tick Visits)
open IteratorResizeCallback (advance selected concrete)

variable {q : Frame} {h : Memory} {k pos : Nat} {s : Progress}
  {v x : V} {tick : Tick State} {z : Trail State}

theorem invoked {fn out} (ok : q.invoke h fn = some out) :
    ∃ idx, fn.callback = q.callback ∧ indexArg q.method.folds fn.args = some idx ∧
      out = (.normal (q.attempt.answer.value idx),{h with extra:=h.extra.push q.change idx}) := by
  obtain ⟨_,cb,ok⟩ := unpack ok
  obtain ⟨i,arg,ok⟩ := unpack ok
  cases ok
  refine ⟨_,?_,arg,rfl⟩
  by_cases same : fn.callback = q.callback
  · exact same
  · rw [guard,ite_eq_right same] at cb
    cases cb

def Frame.observation (q : Frame) (ev : Event) : Option Datum := do
  let fn ← ev.call
  indexArg q.method.folds fn.args

theorem stored {out} (ok : q.loop.store h k v s = some out) : out.2.extra = h.extra := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨result,step,rfl⟩ := Assign.map_some ok
  exact IteratorResizeCallback.unchanged step

theorem replied {out} (ok : q.loop.result h s k x v = some out) :
    out.2.extra = h.extra := by
  rw [Loop.result] at ok
  split at ok <;> first
    | exact stored ok
    | (cases ok;rfl)
    | (split at ok <;> first | exact stored ok | (cases ok;rfl))

theorem slot_update {slot : Option V} {out}
    (ok : q.loop.applySlot s k (.normal slot,h) = some out) :
    out.2.extra = advance h.extra q.change
      (q.observation ⟨k,.normal slot,q.loop.plan s k (.normal slot)⟩) := by
  cases slot with
  | none => cases ok;rfl
  | some x =>
    change q.loop.present h s k x = _ at ok
    change _ = advance _ _ ((q.loop.callFor s k x).bind fun fn =>
      indexArg q.method.folds fn.args)
    rw [Loop.present] at ok
    cases plan : q.loop.callFor s k x with
    | none => rw [plan] at ok;cases ok;rfl
    | some fn =>
      rw [plan] at ok
      obtain ⟨result,hit,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨i,_,read,rfl⟩ := invoked hit
      change q.loop.result _ s k x _ = _ at rest
      dsimp only [Option.bind]
      rw [read]
      exact replied rest

theorem tick_update (smallSize : q.size ≤ 3) (inside : pos < q.loop.length)
    (ok : q.loop.tick h s pos = some tick) :
    tick.heap.extra = advance h.extra q.change (q.observation tick.event) := by
  have valid : q.loop.window.index pos < q.size :=
    ArraySearch.Window.within (w:=q.loop.window) (a:=pos) inside
  have small := Nat.lt_of_lt_of_le valid (Nat.le_trans smallSize
    (show 3 ≤ Arrays.maxLength from by decide))
  obtain ⟨slot,read,checked,ev⟩ := ArrayCallback.tick_iff.mp ok
  have eq := Option.some.inj (read.symm.trans
    (IteratorResizeCallback.probe (p:=q.plan) (h:=h) (big:=false) q.method small))
  cases eq
  rw [ev]
  exact slot_update checked

theorem logTrace {z} (small : q.size ≤ 3) (visits : Visits q.loop h s pos z) :
    z.heap.extra = h.extra.feed q.change (z.events.filterMap q.observation) := by
  induction visits with
  | done => rfl
  | stop inside tick _ =>
    have update := tick_update small inside tick
    dsimp only
    rw [update,List.filterMap_cons]
    split <;> rename_i eq <;> rw [eq] <;> rfl
  | more inside tick _ _ ih =>
    have update := tick_update small inside tick
    dsimp only [ArrayCallback.Trail.prepend]
    rw [ih,update,List.filterMap_cons]
    split <;> rename_i eq <;> rw [eq] <;> rfl

theorem chronological (small : q.size ≤ 3)
    (ok : ArrayCallback.Executes q.ops q.before q.request z) :
    z.heap.extra.logRev.reverse = z.events.filterMap q.observation ∧
    (z.heap.extra.resized = true ↔ 0 < (z.events.filterMap q.observation).length) := by
  rw [logTrace small (traverses small ok),q.fresh.2,
    IteratorResizeCallback.State.chronological,IteratorResizeCallback.State.reached]
  refine ⟨rfl,?_⟩
  change (false = true ∨ 0 < 1 ∧ 1 ≤ 0 + _) ↔ _
  rw [Nat.zero_add]
  constructor
  · rintro (bad | ⟨_,ok⟩)
    · cases bad
    · exact ok
  · exact fun good => .inr ⟨by decide,good⟩

theorem Physical.event {limit e b t} (physical : Physical q e limit b t)
    (numeric : (format e).big = false) (le : Bool) (small : q.size ≤ 3)
    (ok : ArrayCallback.Executes q.ops q.before q.request z)
    {ev : Event} (appears : ev ∈ z.events) :
    ∃ h s pos, ArrayCallback.Prefix q.loop q.start q.loop.begin 0 h s pos ∧
      pos < q.size ∧ ev.index = q.loop.window.index pos ∧
      ev.slot = .normal (selected q.method (concrete tracking e le (phase b t h) ev.index)) := by
  obtain ⟨h,s,pos,tick,path,inside,ran,rfl⟩ := (traverses small ok).locate appears
  obtain ⟨slot,read,_,eq⟩ := ArrayCallback.tick_iff.mp ran
  have valid : q.loop.window.index pos < q.size :=
    ArraySearch.Window.within (w:=q.loop.window) (a:=pos) inside
  have index := Nat.lt_of_lt_of_le valid (Nat.le_trans small
    (show 3 ≤ Arrays.maxLength from by decide))
  have slotEq := Option.some.inj (read.symm.trans (physical.probe numeric h le index))
  refine ⟨h,s,pos,path,inside,ArrayCallback.tick_index ran,?_⟩
  rw [eq,slotEq]
end JsProof.Test262.IteratorAttempt
