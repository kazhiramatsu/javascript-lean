import Test262TypedSwapsStep

/-! ECMA-262 (2025) §23.2.3.25. A run reads lower then upper from the same
heap, commits lower first, and commits upper on the resulting byte history.
Termination and readback for every such run are separate theorems. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSwaps
open Values Objects
open TypedArrays (Element Witness)
open TypedArrays.Mirror (window upper exchange)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized lane)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open TypedSearch (KeyProof)

inductive Steps (w : Witness) (le : Bool) (n : Nat) : Nat → History → History → Prop where
  | done : Steps w le n (n/2) s s
  | more : i < n/2 → Swap w le i (upper n i) s r → Steps w le n (i+1) r t →
      Steps w le n i s t

variable {w : Witness} {le : Bool} {a : Row} {s t : History} {n limit i j : Nat}

theorem Gets.unique {x y : Datum} (valid : ∀ u ∈ s, u.Valid) (one : Gets w le s i x)
    (two : Gets w le s i y) : x = y := by
  let h : Heap Unit := ⟨[],()⟩
  let call : Calls Unit := fun _ _ _ heap => (.typeError,heap)
  have sing := (one _ (DataViews.canonical valid) Unit call h 0).symm.trans
    (two _ (DataViews.canonical valid) Unit call h 0)
  cases sing
  rfl

theorem Swap.updated (source : Cells w le limit a s) (hi : n ≤ limit) (size : w.length = some n)
    (left : i < n) (right : j < n) (away : i ≠ j) (run : Swap w le i j s t) :
    Cells w le limit (exchange a i j) t := by
  obtain ⟨low,high,x,y,r,getL,getH,_,writeL,_,writeH⟩ := run
  have atL := source.gets hi size low left
  have atH := source.gets hi size high right
  have ex := Gets.unique source.valid getL atL
  have ey := Gets.unique source.valid getH atH
  subst x y
  have first := source.store (source.stable j (Nat.lt_of_lt_of_le right hi)) writeL
  have last := first.store (source.stable i (Nat.lt_of_lt_of_le left hi)) writeH
  apply last.transport
  intro k _
  by_cases eq : k = i
  · subst k
    rw [set,ite_eq_right away,set,ite_eq_left rfl,exchange,ite_eq_left rfl]
  rw [set,set,ite_eq_right eq,exchange,ite_eq_right eq]

theorem progresses (hi : n ≤ limit) (size : w.length = some n) (keys : Named n)
    (source : Cells w le limit a s) {r : Nat} (bound : i+r = n/2) :
    ∃ t, Steps w le n i s t := by
  induction r generalizing i a s with
  | zero => rw [Nat.add_zero] at bound;subst i;exact ⟨_,.done⟩
  | succ r ih =>
    rw [Nat.add_succ,← Nat.succ_add] at bound
    have go : i < n/2 := by rw [← bound];exact Nat.le_add_right _ _
    obtain ⟨t,pair,ready⟩ := step source hi size keys go
    obtain ⟨last,loop⟩ := ih ready bound
    exact ⟨last,.more go pair loop⟩

theorem Steps.correct (hi : n ≤ limit) (size : w.length = some n)
    (source : Cells w le limit a s) (run : Steps w le n i s t) :
    Cells w le limit (window a n i) t := by
  induction run generalizing a with
  | done => exact source.transport fun j _ => (TypedArrays.Mirror.done a n j).symm
  | more running one _ ih =>
    have lo := TypedArrays.Mirror.lower_lt running
    have next := one.updated source hi size lo (TypedArrays.Mirror.inside lo)
      (Nat.ne_of_lt (TypedArrays.Mirror.advancing.mpr running))
    exact (ih next).transport fun j _ => TypedArrays.Mirror.remove _ running j

theorem Swap.count (pair : Swap w le i j s t) : t.length = s.length + 2 := by
  obtain ⟨_,_,_,_,_,_,_,_,writeL,_,writeH⟩ := pair
  cases writeL with
  | cons _ _ _ tail =>
    cases tail
    cases writeH with
    | cons _ _ _ tail => cases tail;rfl

theorem Steps.count (run : Steps w le n i s t) :
    t.length + 2*i = s.length + 2*(n/2) := by
  induction run with
  | done => rfl
  | more _ pair _ ih =>
    rw [pair.count,Nat.mul_succ,← Nat.add_assoc] at ih
    rw [Nat.add_right_comm _ 2 (2*(n/2))] at ih
    exact Nat.add_right_cancel ih

theorem Steps.suffix (run : Steps w le n i s t) (pick : Encoding) {id pos : Nat}
    (beyond : (region w le n).start ≤ pos) : replay pick t id pos = replay pick s id pos := by
  induction run with
  | done => rfl
  | more go pair _ ih =>
    obtain ⟨_,_,_,_,_,_,_,_,writeL,_,writeH⟩ := pair
    have lo := TypedArrays.Mirror.lower_lt go
    have low := Nat.le_trans (TypedColumn.monotone_region w le lo) beyond
    have high := Nat.le_trans (TypedColumn.monotone_region w le (TypedArrays.Mirror.inside lo)) beyond
    exact ih.trans ((writeH.later pick high).trans (writeL.later pick low))

structure Complete (w : Witness) (le : Bool) (n limit : Nat) (a : Row)
    (s t : History) (out : Objects.Value) : Prop where
  source : Cells w le limit a s
  size : w.length = some n
  active : n ≤ limit
  run : Steps w le n 0 s t
  identity : out = .object w.id

theorem execute (hi : n ≤ limit) (size : w.length = some n) (keys : Named n)
    (source : Cells w le limit a s) : ∃ t, Complete w le n limit a s t (.object w.id) := by
  obtain ⟨t,run⟩ := progresses hi size keys source (i:=0) (r:=n/2) (Nat.zero_add _)
  exact ⟨t,source,size,hi,run,rfl⟩

variable {out : Objects.Value}

theorem Complete.finished (ok : Complete w le n limit a s t out) :
    Cells w le limit (window a n 0) t :=
  ok.run.correct ok.active ok.size ok.source

theorem Complete.inside (ok : Complete w le n limit a s t out)
    (pick : Encoding) (allowed : Admits pick t) (hi : i < n) :
    (Snapshot.mk w le (replay pick t)).value i = .primitive (a (upper n i)) := by
  rw [ok.finished.read pick allowed i (Nat.lt_of_lt_of_le hi ok.active),TypedArrays.Mirror.reflected _ hi]

theorem Complete.outside (ok : Complete w le n limit a s t out)
    (pick : Encoding) (allowed : Admits pick t) (lo : n ≤ i) (hi : i < limit) :
    (Snapshot.mk w le (replay pick t)).value i = .primitive (a i) := by
  rw [ok.finished.read pick allowed i hi,TypedArrays.Mirror.preserved _ lo]

end JsProof.Test262.TypedSwaps
