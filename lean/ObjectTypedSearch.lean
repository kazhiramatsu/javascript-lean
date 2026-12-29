import ObjectArraySearchSnapshot
import ObjectTypedArray

/-!
ECMA-262 (2025) §§23.2.3.16, 17 and 20. Only the typed receiver's
initial internal length is captured. Offset conversion may change
its live indexed state. Missing keys are skipped by indexOf and
lastIndexOf. Includes still performs Get and compares undefined.
Use the shared ArraySearch windows, comparison and indexed rules.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Search
open Values

open ArraySearch (Method Offset Window Query Trail Visits probe equal answer Snapshot)

abbrev Read := Nat → Option Value

def observe (m : Method) (read : Read) (i : Nat) :=
  match read i with
  | some v => some v
  | none => if m = Method.includes then some Value.undef else none

def step (m : Method) (needle : Value) (read : Read) (i : Nat) :=
  (observe m read i).any fun v => equal m v needle

def seek (m : Method) (needle : Value) (read : Read) (w : Window) (p : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 => if step m needle read (w.index p) then some (w.index p)
    else seek m needle read w (p+1) n

def result (m : Method) (needle : Value) (read : Read) (w : Window) :=
  seek m needle read w 0 w.count

theorem missing :
    step .includes .undef (fun _ => none) i = true ∧
    step .indexOf .undef (fun _ => none) i = false ∧
    step .lastIndexOf .undef (fun _ => none) i = false := ⟨rfl,rfl,rfl⟩

section
variable {S : Type} {q : Query S} {h : Heap S} {r : Read} {p remaining : Nat}

theorem stop (q : Query S) (p : Nat) (r : Read) :
    q.stop p (.normal (observe q.method r (q.window.index p))) =
      if step q.method q.needle r (q.window.index p)
      then some (.normal (some (q.window.index p))) else none := by
  rw [step,ArraySearch.Query.stop]
  cases observe q.method r (q.window.index p) <;> rfl

def SnapshotOf (q : Query S) (h : Heap S) (r : Read) :=
  Snapshot q h (observe q.method r)

theorem traverse (snapshot : SnapshotOf q h r)
    (left : p + remaining = q.window.count) :
    ∃ t : Trail S, Visits q h p t ∧
      t.result = .normal (seek q.method q.needle r q.window p remaining) := by
  induction remaining generalizing p with
  | zero =>
    refine ⟨_,.done ?_,rfl⟩
    rw [← left,Nat.add_zero]
    exact Nat.lt_irrefl _
  | succ n ih =>
    have inside : p < q.window.count := by
      rw [← left]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos n)
    have got := snapshot p inside
    rw [seek]
    by_cases yes : step q.method q.needle r (q.window.index p) = true
    · rw [ite_eq_left yes]
      exact ⟨_,.stop inside got ((stop q p r).trans (ite_eq_left yes)),rfl⟩
    · rw [ite_eq_right yes]
      have remain : p+1+n = q.window.count := by rw [Nat.succ_add];exact left
      obtain ⟨rest,done,ok⟩ := ih remain
      exact ⟨_,.more inside got ((stop q p r).trans (ite_eq_right yes)) done,ok⟩

structure Matched (q : Query S) (h : Heap S) (r : Read) (i : Option Nat) : Prop where
  stable : SnapshotOf q h r
  trace : ∃ t : Trail S, Visits q h 0 t ∧ t.result = .normal i ∧ t.heap = h

variable {i : Option Nat} {k : Nat}

theorem matched (snapshot : SnapshotOf q h r) :
    Matched q h r (result q.method q.needle r q.window) := by
  obtain ⟨t,trace,ok⟩ := traverse snapshot (Nat.zero_add q.window.count)
  exact ⟨snapshot,t,trace,ok,trace.unchanged snapshot⟩

theorem Matched.unique {s : Read} {j : Option Nat} (a : Matched q h r i)
    (b : Matched q h s j) : i = j := by
  obtain ⟨_,x,first,_⟩ := a.trace
  obtain ⟨_,y,second,_⟩ := b.trace
  exact Completion.normal.inj
    (first.symm.trans ((congrArg Trail.result (x.deterministic y)).trans second))

theorem Matched.first (yes : Matched q h r (some k)) :
    ∃ j v, ArraySearch.Prefix q h 0 h j ∧ j < q.window.count ∧ k = q.window.index j ∧
      k < q.window.length ∧ observe q.method r k = some v ∧ equal q.method v q.needle = true := by
  obtain ⟨_,trace,ok,_⟩ := yes.trace
  exact trace.snapshot_hit yes.stable ok

theorem Matched.none (yes : Matched q h r none) :
    ArraySearch.Prefix q h 0 h q.window.count := by
  obtain ⟨_,trace,ok,_⟩ := yes.trace
  exact trace.snapshot_miss yes.stable ok

end

end JsProof.Objects.TypedArrays.Search
