import Test262IteratorAttemptMachine

/-!
Initial allocation succeeds. For each later resize use the ordinary
unshared algorithm, with HostResizeArrayBuffer returning unhandled.
A failed CreateByteDataBlock is caught before the receiver is updated.
The next call takes exactly the byte block left by the first call.
No assumption is needed about the machine's native byte order.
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

open IteratorResizeCallback (selected concrete atIndex live)

def freshBlock (e : Element) (limit : Nat) : Block := ⟨3*e.bytes,limit*e.bytes,zeros⟩

structure Clear (e : Element) (limit n : Nat) (b : Block) : Prop where
  bound : n ≤ limit
  size : b.size = n*e.bytes
  maximum : b.maximum = limit*e.bytes
  zero : ∀ i, b.data 0 i = 0

structure Physical (q : Frame) (e : Element) (limit : Nat) (b t : Block) : Prop where
  initial : Clear e limit q.size b
  attempt : Resizable.Resize 0 b (q.attempt.size*e.bytes) q.allowed (q.allowed,t)
  finalBlock : Clear e limit q.after t

variable {n limit i : Nat} {q : Frame} {e : Element} {le : Bool} {b t : Block}

theorem clear (e : Element) (room : 3 ≤ limit) : Clear e limit 3 (freshBlock e limit) :=
  ⟨room,rfl,rfl,fun _ => rfl⟩

theorem physical (initial : Clear e limit q.size b) (valid : q.attempt.size ≤ limit) :
    ∃ t, Physical q e limit b t := by
  have room := Nat.mul_le_mul_right e.bytes valid
  rw [← initial.maximum] at room
  cases allow : q.allowed with
  | false =>
    refine ⟨b,initial,?_,?_⟩
    · rw [allow];exact .unavailable room
    · rw [Frame.after,allow];exact initial
  | true =>
    refine ⟨Resizable.resized 0 b (q.attempt.size*e.bytes),initial,?_,?_⟩
    · rw [allow];exact .transferred room
    · rw [Frame.after,allow]
      refine ⟨valid,rfl,initial.maximum,?_⟩
      intro j
      unfold Resizable.resized
      dsimp only
      rw [Resizable.copyPrefix,ite_eq_left rfl,initial.zero,ite_self]

theorem Physical.caught (p : Physical q e limit b t) (failed : q.allowed = false) : t = b := by
  have step := p.attempt
  rw [failed] at step
  exact step.refused.1

theorem Physical.changed (p : Physical q e limit b t) (success : q.allowed = true) :
    t.size = q.attempt.size*e.bytes := by rw [p.finalBlock.size,Frame.after,success];rfl

theorem Clear.length (p : Clear e limit n b) : (tracking.record e b).length = some n := by
  rw [IteratorResize.Region.record,p.size,
    TypedArrays.live_length (IteratorResize.construct (r:=tracking) (Nat.zero_le n) e).2]
  change some ((n*e.bytes - 0*e.bytes) / e.bytes) = _
  rw [Nat.zero_mul,Nat.sub_zero,Nat.mul_div_cancel _ e.positive]

theorem Clear.loaded (p : Clear e limit n b) (numeric : (format e).big = false)
    (le : Bool) (i : Nat) : load e le i b = ArrayFrom.index 0 := by
  change (format e).decode (DataViews.pack (b.data 0) le (i*e.bytes) e.bytes) = _
  rw [DataViews.pack_zero p.zero,ForOf.Resize.zero,scalar,numeric];rfl

def phase (b t : Block) (h : Memory) := if h.extra.resized then t else b

theorem Physical.stage (p : Physical q e limit b t) (h : Memory) :
    Clear e limit (q.plan.atState h.extra).size (phase b t h) := by
  rw [phase,Plan.atState]
  cases used : h.extra.resized with
  | false => exact p.initial
  | true =>
    have post := p.finalBlock
    rw [Plan.resized,Frame.plan]
    rw [Frame.after] at post
    cases allow : q.allowed <;> rw [allow] at post <;> exact post

theorem unchanged_cell (q : Frame) (h : Memory) (i : Nat) :
    (q.plan.atState h.extra).cell i = 0 := by
  unfold Plan.atState Plan.resized Frame.plan
  cases h.extra.resized <;> cases q.allowed <;> try rfl
  change (if i < q.size then 0 else 0) = (0 : Nat)
  rw [ite_self]

theorem Physical.read (p : Physical q e limit b t) (numeric : (format e).big = false)
    (h : Memory) (le : Bool) (i : Nat) :
    concrete tracking e le (phase b t h) i = q.plan.read false h i := by
  have image := p.stage h
  change concrete tracking e le _ i = atIndex false tracking (q.plan.atState h.extra) i
  rw [IteratorResizeCallback.concrete,live,image.length,atIndex,count_tracking,unchanged_cell,image.loaded numeric]
  change (if decide (i < (q.plan.atState h.extra).size) then some (ArrayFrom.index 0) else none) = _
  by_cases yes : i < (q.plan.atState h.extra).size
  · rw [ite_eq_left (decide_eq_true yes),ite_eq_left yes];rfl
  · rw [ite_eq_right (fun h => yes (of_decide_eq_true h)),ite_eq_right yes]

theorem Physical.probe (p : Physical q e limit b t) (numeric : (format e).big = false)
    (h : Memory) (le : Bool) (small : i < Arrays.maxLength) :
    q.loop.probe h i =
      some (.normal (selected q.method (concrete tracking e le (phase b t h) i)),h) := by
  rw [p.read numeric]
  exact IteratorResizeCallback.probe q.method small
end JsProof.Test262.IteratorAttempt
