import ObjectArrayCallbackTrace
import ObjectArrayIndex
import ObjectRules

/-!
Index-free intervals on ordinary receivers. A gap is checked against
the current heap, including every prototype and non-enumerable key.
Eligible lengths fit the array-index space. Neither proxies nor exotic
has-property operations may use this rule.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayCallback.Gap
open Values

open Assign (indexKey)

variable {S : Type}

structure Span where
  start : Nat
  stop : Nat
  length : Nat
  descending : Bool

def Span.position (a : Span) (index : Nat) :=
  if a.descending then a.length - (index+1) else index

def Span.outside (a : Span) (k : Key) : Bool :=
  match k.arrayIndex with
  | none => true
  | some i => decide (i ≥ a.length ∨ a.position i < a.start ∨ a.stop ≤ a.position i)

def span (q : Loop S) (lo hi : Nat) : Span :=
  ⟨lo,hi,q.length,q.method.descending⟩

def clear (a : Span) (h : Heap S) (id : ObjectId) : Nat → Bool
  | 0 => false
  | n+1 =>
    match h.node id with
    | none => false
    | some o =>
      o.creationOrder.all a.outside &&
        match o.prototype with
        | none => true
        | some parent => clear a h parent n

def ordinary (ops : ArrayCallback.Ops S) :=
  ∃ calls box convert, ops.base = ArraySearch.ordinary calls box convert

def skipped (q : Loop S) (h : Heap S) (lo hi : Nat) : Bool :=
  decide (lo ≤ hi ∧ hi ≤ q.length ∧ q.length ≤ Arrays.maxLength ∧ q.method.probe ≠ .includes) &&
    (decide (lo = hi) || clear (span q lo hi) h q.receiver h.nodes.length)

variable {h : Heap S} {q : Loop S} {lo hi pos : Nat} {a : Span}

theorem position_index (small : pos < q.length) :
    (span q lo hi).position (q.window.index pos) = pos := by
  change (if q.method.descending then q.length - (q.window.index pos + 1)
    else q.window.index pos) = _
  unfold Loop.window Method.window ArraySearch.Window.index ArraySearch.Window.count
  cases back : q.method.descending
  · exact Nat.zero_add _
  · change q.length - (q.length - (pos+1) + 1) = pos
    rw [← Nat.sub_sub,Nat.sub_sub_self small]
    exact Nat.add_sub_cancel pos 1

theorem inside (bound : q.length ≤ Arrays.maxLength) (limit : hi ≤ q.length)
    (lower : lo ≤ pos) (upper : pos < hi) :
    (span q lo hi).outside (indexKey (q.window.index pos)) ≠ true := by
  have small := Nat.lt_of_lt_of_le upper limit
  have valid : q.window.index pos < q.length := q.window.within small
  rw [Span.outside,Arrays.indexKey_parses (Nat.lt_of_lt_of_le valid bound)]
  dsimp only
  rw [position_index small]
  intro yes
  rcases of_decide_eq_true yes with high|early|late
  · exact Nat.not_le_of_lt valid high
  · exact Nat.not_lt_of_le lower early
  · exact Nat.not_le_of_lt upper late

theorem missing {id n k} (ok : clear a h id n = true) (within : a.outside k ≠ true) :
    Search h id k n none := by
  induction n generalizing id with
  | zero => cases ok
  | succ n ih =>
    rw [clear] at ok
    cases node : h.node id with
    | none => rw [node] at ok; cases ok
    | some o =>
      rw [node] at ok
      obtain ⟨own,parents⟩ := Bool.and_eq_true_iff.mp ok
      have absent : o.own k = none := by
        cases desc : o.own k with
        | none => rfl
        | some d =>
          have member := (o.mem_creationOrder k).mpr (by rw [desc]; rfl)
          exact False.elim (within ((Values.checked_all ..).mp own k member))
      cases proto : o.prototype with
      | none => exact .missing node absent proto
      | some i =>
        rw [proto] at parents
        exact .parent node absent proto (ih parents)

theorem probe_missing (base : ordinary q.ops) (ok : skipped q h lo hi = true)
    (lower : lo ≤ pos) (upper : pos < hi) :
    q.probe h (q.window.index pos) = some (.normal none,h) := by
  obtain ⟨calls,box,convert,same⟩ := base
  obtain ⟨limits,free⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,limit,bound,kind⟩ := of_decide_eq_true limits
  have ne : decide (lo = hi) = false := by
    rw [decide_eq_false_iff_not]
    exact Nat.ne_of_lt (Nat.lt_of_le_of_lt lower upper)
  rw [ne,Bool.false_or] at free
  have absent := (missing free (inside bound limit lower upper)).run
  rw [Loop.probe,same]
  apply ArraySearch.missing kind
  change (search h q.receiver _ h.nodes.length).map _ = _
  rw [absent]; rfl

end JsProof.Objects.ArrayCallback.Gap
