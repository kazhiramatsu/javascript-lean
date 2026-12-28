import ObjectArraySearchGap

/-!
A proposed list of positions is never trusted. Ordinary absence
must hold in the current state before each probe, even when a
preceding getter added or deleted indexed properties.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArraySearch.Gap
open Values

variable {S : Type}

def path (q : Query S) (h : Heap S) (start : Nat) :
    List Nat → Option (Outcome S (Option Nat))
  | [] =>
    if skipped q h start q.window.count then some (.normal none,h) else none
  | pos::tail => do
    guard (skipped q h start pos && decide (pos < q.window.count))
    let (slot,t) ← q.atPosition h pos
    match q.stop pos slot with
    | some result => return (result,t)
    | none => path q t (pos+1) tail

def Realized (q : Query S) (h : Heap S) (pos : Nat) (out : Outcome S (Option Nat)) :=
  ∃ tr, Visits q h pos tr ∧ (tr.result,tr.heap) = out

variable {q : Query S} {h : Heap S} {lo hi pos : Nat}
  {out : Outcome S (Option Nat)} {keys : List Nat}

theorem one (empty : q.atPosition h pos = some (.normal none,h))
    (inside : pos < q.window.count) (tail : Realized q h (pos+1) out) :
    Realized q h pos out := by
  obtain ⟨r,rest,eq⟩ := tail
  exact ⟨_,.more inside empty rfl rest,eq⟩

theorem fill (length : lo ≤ hi) (cap : hi ≤ q.window.count)
    (empty : ∀ i, lo ≤ i → i < hi → q.atPosition h i = some (.normal none,h))
    (tail : Realized q h hi out) : Realized q h lo out := by
  induction hi with
  | zero =>
    have eq := Nat.eq_zero_of_le_zero length
    rw [eq]; exact tail
  | succ hi ih =>
    rcases Nat.eq_or_lt_of_le length with eq | lt
    · rw [eq]; exact tail
    · have lt := Nat.le_of_lt_succ lt
      exact ih lt (Nat.le_of_lt cap)
        (fun i a b => empty i a (Nat.lt_succ_of_lt b))
        (one (empty hi lt (Nat.lt_succ_self hi)) cap tail)

theorem restore (base : Plain q.ops) (ok : skipped q h lo hi = true)
    (tail : Realized q h hi out) : Realized q h lo out := by
  obtain ⟨start,stop,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  exact fill start stop (fun _ => probe_missing base ok) tail

theorem path_sound (base : Plain q.ops) (ok : path q h pos keys = some out) :
    Realized q h pos out := by
  induction keys generalizing h pos with
  | nil =>
    rw [path] at ok
    split at ok
    · next empty =>
      cases ok
      exact restore base empty ⟨_,.done (Nat.not_lt.mpr (Nat.le_refl _)),rfl⟩
    · cases ok
  | cons n ns ih =>
    obtain ⟨_,checked,rest⟩ := Assign.bind_some_iff.mp ok
    have yes : (skipped q h pos n && decide (n < q.window.count)) = true := by
      by_cases a : (skipped q h pos n && decide (n < q.window.count)) = true
      · exact a
      · rw [guard,ite_eq_right a] at checked
        cases checked
    obtain ⟨gap,inside⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨⟨slot,t⟩,ran,tail⟩ := Assign.bind_some_iff.mp rest
    apply restore base gap
    dsimp only at tail
    cases which : q.stop n slot with
    | some v =>
      rw [which] at tail
      cases tail
      exact ⟨_,.stop (of_decide_eq_true inside) ran which,rfl⟩
    | none =>
      rw [which] at tail
      obtain ⟨_,later,eq⟩ := ih tail
      exact ⟨_,.more (of_decide_eq_true inside) ran which later,eq⟩

end JsProof.Objects.ArraySearch.Gap
