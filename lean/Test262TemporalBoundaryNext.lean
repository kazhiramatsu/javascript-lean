import Test262TemporalBoundaryArray

/-!
Take the next element from the actual array. Even the last, exhausted
step re-reads length and allocates its own result object. No value
property is required after a true done flag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary
open Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params)
open Civil.Shift (Amount)


open Objects
open GeneratorMeta (key str V)
open TemporalMerge (Calendars At OptionAt Prepared origin prepare put)
open TemporalDay (Extension same grow)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TopLevel (Env)
open TemporalChain (Vars Write)

namespace Dense
open Iteration
open TemporalMonth (data_read running)
open ArrayCallback.Dense (buffer)

def layout (r : Host) : Indexed.Layout := ⟨r.objectProto,r.arrayProto⟩

def result (r : Host) (w : World S) (v : V) (done : Bool) :=
  w.push (IteratorResult.object r.objectProto v done) none

structure Yield (r : Host) (i k : Nat) (w : World S) (v : V) (t : World S) : Prop where
  step : Indexed.Step (Indexed.plain (layout r)) (running w i k)
    (w.heap.nodes.length,running t i (k+1))
  done : Indexed.read t.heap w.heap.nodes.length IteratorResult.doneKey =
    some (.primitive (.flag false))
  value : Indexed.read t.heap w.heap.nodes.length IteratorResult.valueKey = some v
  kept : w.extendsHeap t

structure Stop (r : Host) (i k : Nat) (w t : World S) : Prop where
  step : Indexed.Step (Indexed.plain (layout r)) (running w i k)
    (w.heap.nodes.length,Indexed.stopped (running t i k))
  done : Indexed.read t.heap w.heap.nodes.length IteratorResult.doneKey =
    some (.primitive (.flag true))
  kept : w.extendsHeap t

variable {S : Type} {w t u : World S} {r : Host} {p : Params}
  {c b a : Calendars} {i j id : ObjectId} {v z out : DateValue} {d : Amount}
  {sub back : Bool}
variable {xs ys : List V} {k : Nat} {x : V}

theorem position (hit : xs.drop k = x::ys) :
    k < xs.length ∧ Arrays.slot (xs.map some) k = some x ∧ xs.drop (k+1) = ys := by
  induction k generalizing xs with
  | zero =>
    rw [List.drop_zero] at hit
    subst xs
    exact ⟨Nat.zero_lt_succ _,rfl,rfl⟩
  | succ k ih =>
    cases xs with
    | nil => contradiction
    | cons _ xs =>
      obtain ⟨lt,found,rest⟩ := ih (xs:=xs) hit
      exact ⟨Nat.succ_lt_succ lt,found,rest⟩

theorem pull (h : Table r w i xs) (hit : xs.drop k = x::ys) :
    Yield r i k w x (result r w x false) := by
  let o := IteratorResult.object r.objectProto x false
  let u := result r w x false
  have atResult : u.heap.node w.heap.nodes.length = some o := w.heap.node_allocate _
  refine ⟨?_,data_read atResult (a:=true) (b:=true) (c:=true) rfl,
    data_read atResult (a:=true) (b:=true) (c:=true) rfl,w.push_preserves _ _⟩
  obtain ⟨lt,found,_⟩ := position hit
  have len : (Indexed.plain (layout r)).length (running w i k) i =
      some (xs.length,running w i k) := by
    dsimp only [Indexed.plain,running]
    rw [measured h];rfl
  have small : (xs.map some).length ≤ Arrays.maxLength := by rw [List.length_map];exact h.fits
  have own : (buffer (some r.arrayProto) xs).own (Assign.indexKey k) = some (.fresh x) := by
    rw [buffer,Arrays.build_slot _ _ small (Nat.lt_of_lt_of_le lt h.fits),found];rfl
  have cell := data_read (w:=w) (i:=i) (o:=TemporalChain.dense r.host xs) h.node own
  have lookup : (Indexed.plain (layout r)).element (running w i (k+1)) i k =
      some (x,running w i (k+1)) := by
    dsimp only [Indexed.plain,running]
    rw [cell];rfl
  exact Indexed.Step.emit (w:=running w i k) rfl len h.limit lt (.value lookup)

theorem stop (h : Table r w i xs) (over : xs.drop k = []) :
    Stop r i k w (result r w .undef true) := by
  let o := IteratorResult.object r.objectProto .undef true
  have atResult : (result r w .undef true).heap.node w.heap.nodes.length = some o :=
    w.heap.node_allocate _
  have len : (Indexed.plain (layout r)).length (running w i k) i =
      some (xs.length,running w i k) := by
    dsimp only [Indexed.plain,running]
    rw [measured h];rfl
  have enough : xs.length ≤ k := by
    have eq := congrArg List.length over
    rw [List.length_drop,List.length_nil] at eq
    exact Nat.le_of_sub_eq_zero eq
  exact ⟨Indexed.Step.exhausted (w:=running w i k) rfl len h.limit enough,
    data_read atResult (a:=true) (b:=true) (c:=true) rfl,w.push_preserves _ _⟩
end Dense

end JsProof.Test262.TemporalBoundary
