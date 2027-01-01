import FlowClassInspectThen
import FlowObjectEffect
import FlowClassRetarget
import ObjectArraySort

/-! Stable order for the profile's pure key comparators. Decorate
    every observed element with its original position before any writes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.SortSchedule
open Objects
open Objects.ArraySort (Ops Request Entry Keyer)
abbrev Schedule := ArraySort.Plan
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}

open Linear (effect sequence fetch)
open Linear.Query (Reads)

variable {W : Type}

def decorate (key : Keyer) (i : Nat) : List Objects.Value → Linear.Code W (List Entry)
  | [] => .done []
  | x :: xs => fetch (key x) fun k =>
    (decorate key (i+1) xs).bind fun tail => .done (⟨k,i,x⟩ :: tail)

theorem decorated (h : W) (key i xs) :
    Reads h (decorate key i xs) (ArraySort.decorate key i xs) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [decorate,ArraySort.decorate]
    apply Reads.fetch
    intro k
    exact Reads.map (k := fun tail => ⟨k,i,x⟩ :: tail) (ih (i+1))

def insert (x : Entry) : List Entry → Linear.Code W (List Entry)
  | [] => .done [x]
  | y :: ys => .read fun _ =>
    if ArraySort.le x.key y.key then .done (x :: y :: ys)
    else (insert x ys).bind fun tail => .done (y :: tail)

theorem inserted (h : W) (x ys) :
    effect (insert x ys) h = some (ArraySort.insert x ys,h) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [insert,effect,ArraySort.insert]
    cases ArraySort.le x.key y.key with
    | true => rfl
    | false =>
      rw [ite_eq_right Bool.false_ne_true,sequence,ih]
      rfl

def order : List Entry → Linear.Code W (List Entry)
  | [] => .done []
  | x :: xs => (order xs).bind (insert x)

theorem ordered (h : W) (xs) :
    effect (order xs) h = some (ArraySort.order xs,h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [order,sequence,ih,ArraySort.order]
    exact inserted h x _

def arrange (key : Keyer) (xs : List Objects.Value) : Linear.Code W (List Objects.Value) :=
  (decorate key 0 xs).bind fun entries =>
    (order entries).bind fun rows => .done (rows.map Entry.value)

theorem arranged (h : W) (key xs) :
    Reads h (arrange key xs) (ArraySort.sorted key xs) := by
  rw [Reads,arrange,sequence,ArraySort.sorted,show effect (decorate key 0 xs) h = _ from
    decorated h key 0 xs]
  cases ArraySort.decorate key 0 xs with
  | none => rfl
  | some entries =>
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,ordered]
    rfl

theorem stable {key xs ys} {h t : W} :
    VM.Trace Linear.expansion (VM.start (arrange key xs) h) (VM.start (.done ys) t) ↔
      ArraySort.Ordered key xs ys ∧ t = h := by
  rw [(arranged h key xs).trace,ArraySort.sorted_iff]

end JsProof.Flow.SortSchedule
