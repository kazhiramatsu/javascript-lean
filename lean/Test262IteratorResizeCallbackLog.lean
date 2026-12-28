import Test262IteratorResizeCallbackObserve

/-!
Recover a chronological list of actual helper arguments from the
ArrayCallback event trace. Skipped indices and uninvoked initial
accumulators do not contribute. Output descriptor writes may change
the array, but cannot change the helper's progress.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Fill written extent Region Site Change owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site)
open Assign (lengthKey indexKey)
open ArrayCallback (Loop Event Progress Tick Control Visits)

variable {c : Case} {big : Bool} {h t : Memory} {i k pos : Nat} {s : Progress}
  {v x : V} {tick : Tick State}

theorem unchanged {out} (ok : ArrayFrom.arrayDefine h i k v = some out) :
    out.2.extra = h.extra := by
  unfold ArrayFrom.arrayDefine at ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨_,b⟩,_,ok⟩ := unpack ok
  cases b with
  | false => cases ok
  | true =>
    obtain ⟨_,_,ok⟩ := unpack ok
    obtain ⟨_,_,ok⟩ := unpack ok
    cases ok
    rfl

theorem stored {out} (ok : (c.loop big).store h k v s = some out) : out.2.extra = h.extra := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨result,step,rfl⟩ := Assign.map_some ok
  exact unchanged step

theorem replied {out} (ok : (c.loop big).result h s k x v = some out) :
    out.2.extra = h.extra := by
  rw [Loop.result] at ok
  split at ok <;> first
    | exact stored ok
    | (cases ok;rfl)
    | (split at ok <;> first | exact stored ok | (cases ok;rfl))

def Case.observation (c : Case) (ev : Event) : Option Datum := do
  let fn ← ev.call
  normalize (← c.handler.cell fn.args)

def advance (s : State) (u : Change) (d : Option Datum) :=
  match d with | some v => s.push u v | none => s

theorem slot_update {slot : Option V} {out}
    (ok : (c.loop big).applySlot s k (.normal slot,h) = some out) :
    out.2.extra = advance h.extra c.change
      (c.observation ⟨k,.normal slot,(c.loop big).plan s k (.normal slot)⟩) := by
  cases slot with
  | none => cases ok;rfl
  | some x =>
    change (c.loop big).present h s k x = _ at ok
    change _ = advance _ _ (((c.loop big).callFor s k x).bind fun fn =>
      (c.handler.cell fn.args).bind normalize)
    rw [Loop.present] at ok
    cases plan : (c.loop big).callFor s k x with
    | none => rw [plan] at ok;cases ok;rfl
    | some fn =>
      rw [plan] at ok
      obtain ⟨result,hit,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨cell,d,_,read,logged,rfl⟩ := handled hit
      change (c.loop big).result _ s k x _ = _ at rest
      dsimp only [Option.bind]
      rw [read]
      dsimp only [Option.bind]
      rw [logged]
      exact replied rest

theorem tick_update (inside : pos < (c.loop big).length)
    (ok : (c.loop big).tick h s pos = some tick) :
    tick.heap.extra = advance h.extra c.change (c.observation tick.event) := by
  have valid : (c.loop big).window.index pos < c.length :=
    ArraySearch.Window.within (w:=(c.loop big).window) (a:=pos) inside
  have small := Nat.lt_of_lt_of_le valid (Nat.le_trans c.bound
    (show 4 ≤ Arrays.maxLength from by decide))
  obtain ⟨slot,read,checked,ev⟩ := ArrayCallback.tick_iff.mp ok
  have eq := Option.some.inj (read.symm.trans
    (probe (p:=c.plan) (h:=h) (big:=big) c.method small))
  cases eq
  rw [ev]
  exact slot_update checked

def State.feed (s : State) (u : Change) : List Datum → State
  | [] => s
  | d :: rest => (s.push u d).feed u rest

theorem logTrace {z} (visits : Visits (c.loop big) h s pos z) :
    z.heap.extra = h.extra.feed c.change (z.events.filterMap c.observation) := by
  induction visits with
  | done => rfl
  | stop inside tick _ =>
    have update := tick_update inside tick
    dsimp only
    rw [update,List.filterMap_cons]
    split <;> rename_i eq <;> rw [eq] <;> rfl
  | more inside tick _ _ ih =>
    have update := tick_update inside tick
    dsimp only [ArrayCallback.Trail.prepend]
    rw [ih,update,List.filterMap_cons]
    split <;> rename_i eq <;> rw [eq] <;> rfl
theorem State.chronological (s : State) (u : Change) (vs : List Datum) :
    (s.feed u vs).logRev.reverse = s.logRev.reverse ++ vs := by
  induction vs generalizing s with
  | nil => rw [State.feed,List.append_nil]
  | cons d rest ih =>
    rw [State.feed,ih]
    change (d :: s.logRev).reverse ++ rest = _
    rw [List.reverse_cons,List.append_assoc];rfl

theorem State.reached (s : State) (u : Change) (vs : List Datum) :
    (s.feed u vs).resized = true ↔ s.resized = true ∨
      s.logRev.length < u.after ∧ u.after ≤ s.logRev.length + vs.length := by
  induction vs generalizing s with
  | nil =>
    refine ⟨fun hit => .inl hit,?_⟩
    rintro (hit | ⟨lt,le⟩)
    · exact hit
    · exact False.elim (Nat.not_lt_of_ge le lt)
  | cons d rest ih =>
    rw [State.feed,ih]
    simp only [State.push,Bool.or_eq_true,decide_eq_true_eq,List.length_cons,
      Nat.succ_add,Nat.add_succ]
    constructor
    · rintro ((old | now) | ⟨lt,le⟩)
      · exact .inl old
      · exact .inr ⟨Nat.le_of_eq now,Nat.le_trans (Nat.le_of_eq now.symm)
          (Nat.succ_le_succ (Nat.le_add_right ..))⟩
      · exact .inr ⟨Nat.le_of_succ_le lt,le⟩
    · rintro (old | ⟨lt,le⟩)
      · exact .inl (.inl old)
      · cases Nat.lt_or_eq_of_le lt with
        | inl later => exact .inr ⟨later,le⟩
        | inr now => exact .inl (.inr now)

theorem Case.start_extra (c : Case) : c.start.extra = {} := by
  rw [Case.start]
  split <;> rfl

theorem Verified.trace {z} (ok : Verified c big z) :
    z.heap.extra = ({} : State).feed c.change (z.events.filterMap c.observation) := by
  rw [logTrace (traverses ok.steps),Case.start_extra]

theorem Verified.chronological {z} (ok : Verified c big z) :
    z.events.filterMap c.observation = c.values := by
  have values := ok.values
  rw [ok.trace,State.chronological] at values
  exact values

theorem Verified.trigger {z} (ok : Verified c big z) :
    0 < c.change.after ∧ c.change.after ≤ c.values.length := by
  have hit := ok.resized
  rw [ok.trace,ok.chronological,State.reached] at hit
  rcases hit with old|⟨lt,le⟩
  · cases old
  · change c.change.after ≤ 0 + c.values.length at le
    rw [Nat.zero_add] at le
    exact ⟨lt,le⟩
end JsProof.Test262.IteratorResizeCallback
