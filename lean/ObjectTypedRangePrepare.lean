import ObjectTypedRangeLimit
import ObjectOutcomeTrace

/-!
Argument and validation phases of §23.2.3.6 and §23.2.3.9.
The operations close over a receiver. A failed brand or an
out-of-bounds view gives no length. Conversion failures propagate
the heap of the exact abrupt completion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Ranges
open Values

open DataViews (Bytes Span pack_congr)
open Transfer (Octets octets Moved position lane)
open ArrayRange (Copy)

structure Ops (S : Type) where
  check : Heap S → Option Nat
  number : Heap S → Value → Option (Outcome S Number)
  scalar : Heap S → Value → Option (Outcome S Datum)

inductive Request where
  | copyWithin (target start stop : Value)
  | fill (value start stop : Value)
  deriving Repr, Lean.ToExpr

inductive Plan where
  | copyWithin (interval : Copy) (bound : Nat)
  | fill (value : Datum) (start finish : Nat)
  deriving Repr

variable {S : Type}
open ArraySearch (truncate)
open ArrayEdit (relative)
open Outcome (after Follows after_iff)

def checked (ops : Ops S) (h : Heap S) (commit : Nat → Plan) : Option (Outcome S Plan) :=
  match ops.check h with
  | none => some (.typeError,h)
  | some len => some (.normal (commit len),h)

def revisit (ops : Ops S) (n d s e : Nat) (h : Heap S) : Option (Outcome S Plan) :=
  let c := Copy.make n d s e
  if c.count = 0 then some (.normal (.copyWithin c n),h)
  else checked ops h (.copyWithin c)

def endAt (ops : Ops S) (n : Nat) (h : Heap S) (v : Value) : Option (Outcome S Nat) :=
  match v with
  | .primitive .undef => some (.normal n,h)
  | x => (ops.number h x).map (Outcome.map fun d => relative n (truncate d))

abbrev Commit (S : Type) := Nat → Nat → Heap S → Option (Outcome S Plan)

def interval (ops : Ops S) (n : Nat) (h : Heap S) (a b : Value) (finish : Commit S) :=
  after (ops.number h a) fun first t =>
    after (endAt ops n t b) (finish (relative n (truncate first)))

def convert (ops : Ops S) (n : Nat) (h : Heap S) : Request → Option (Outcome S Plan)
  | .copyWithin x a b =>
    after (ops.number h x) fun d t =>
      interval ops n t a b (revisit ops n (relative n (truncate d)))
  | .fill x a b =>
    after (ops.scalar h x) fun v t =>
      interval ops n t a b (fun s e u => checked ops u (fun len => .fill v s (min e len)))

def prepare (ops : Ops S) (h : Heap S) (q : Request) : Option (Outcome S Plan) :=
  match ops.check h with
  | none => some (.typeError,h)
  | some n => convert ops n h q

def Interval (ops : Ops S) (n : Nat) (h : Heap S) (a b : Value) (finish : Commit S) :=
  Follows (fun out => ops.number h a = some out) fun first t =>
    Follows (fun out => endAt ops n t b = some out) fun e u out =>
      finish (relative n (truncate first)) e u = some out

def Converts (ops : Ops S) (n : Nat) (h : Heap S) : Request → Outcome S Plan → Prop
  | .copyWithin x a b =>
    Follows (fun out => ops.number h x = some out) fun d t =>
      Interval ops n t a b (revisit ops n (relative n (truncate d)))
  | .fill x a b =>
    Follows (fun out => ops.scalar h x = some out) fun v t =>
      Interval ops n t a b (fun s e u => checked ops u (fun len => .fill v s (min e len)))

inductive Runs (ops : Ops S) (h : Heap S) (q : Request) : Outcome S Plan → Prop where
  | invalid : ops.check h = none → Runs ops h q (.typeError,h)
  | valid : ops.check h = some len → Converts ops len h q out → Runs ops h q out

variable {ops : Ops S} {n d s e : Nat} {h t : Heap S} {q : Request} {out : Outcome S Plan}

theorem interval_iff {a b : Value} {finish : Commit S} :
    interval ops n h a b finish = some out ↔ Interval ops n h a b finish out :=
  after_iff (fun _ => Iff.rfl) (fun _ _ => after_iff (fun _ => Iff.rfl) (fun _ _ => Iff.rfl))

theorem converts_iff : convert ops n h q = some out ↔ Converts ops n h q out := by
  cases q <;> exact after_iff (fun _ => Iff.rfl) (fun _ _ => interval_iff)

theorem runs_iff : prepare ops h q = some out ↔ Runs ops h q out := by
  constructor
  · intro ok
    cases check : ops.check h with
    | none => rw [prepare,check] at ok;cases ok;exact .invalid check
    | some n => rw [prepare,check] at ok;exact .valid check (converts_iff.mp ok)
  · intro done
    cases done with
    | invalid bad => rw [prepare,bad]
    | valid ok conv => rw [prepare,ok];exact converts_iff.mpr conv

theorem empty_copy (empty : (Copy.make n d s e).count = 0) :
    revisit ops n d s e h = some (.normal (.copyWithin (.make n d s e) n),h) :=
  ite_eq_left empty

theorem copy_lost (positive : (Copy.make n d s e).count ≠ 0) (lost : ops.check h = none) :
    revisit ops n d s e h = some (.typeError,h) := by
  unfold revisit
  rw [ite_eq_right positive,checked,lost]

theorem fill_lost (v : Datum) (s e : Nat) (lost : ops.check h = none) :
    checked ops h (fun len => .fill v s (min e len)) = some (.typeError,h) := by
  rw [checked,lost]

theorem refreshed {m : Nat} (positive : (Copy.make n d s e).count ≠ 0)
    (live : ops.check h = some m) :
    revisit ops n d s e h = some (.normal (.copyWithin (.make n d s e) m),h) := by
  unfold revisit
  rw [ite_eq_right positive,checked,live]

end JsProof.Objects.TypedArrays.Ranges
