import ObjectArrayCallbackGap

/-!
A finite schedule proposes positions to inspect. Between proposals
there must be a checked absent interval on the current heap.
A successful schedule implies an execution of the unabridged Visits
rules, including each individual skipped slot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayCallback.Gap
open Values

variable {S : Type}

def path (q : Loop S) (h : Heap S) (s : Progress) (start : Nat) :
    List Nat → Option (Outcome S Value)
  | [] =>
    if skipped q h start q.length then some (q.finish s,h) else none
  | pos::tail => do
    guard (skipped q h start pos && decide (pos < q.length))
    let tick ← q.tick h s pos
    match nextStep tick.result with
    | .finish v => return (v,tick.heap)
    | .advance next => path q tick.heap next (pos+1) tail

def Realized (q : Loop S) (h : Heap S) (s : Progress) (pos : Nat) (out : Outcome S Value) :=
  ∃ r, Visits q h s pos r ∧ (r.result,r.heap) = out

variable {q : Loop S} {h : Heap S} {s : Progress} {lo hi pos : Nat}
  {out : Outcome S Value} {keys : List Nat}

theorem one (empty : q.probe h (q.window.index pos) = some (.normal none,h))
    (inside : pos < q.length) (tail : Realized q h s (pos+1) out) :
    Realized q h s pos out := by
  let step : Tick S := ⟨⟨q.window.index pos,.normal none,none⟩,.normal (.more s),h⟩
  have tick : q.tick h s pos = some step := by
    rw [Loop.tick]
    dsimp only
    rw [empty]; rfl
  obtain ⟨r,rest,eq⟩ := tail
  exact ⟨_,.more inside tick rfl rest,eq⟩

theorem fill (length : lo ≤ hi) (cap : hi ≤ q.length)
    (empty : ∀ i, lo ≤ i → i < hi → q.probe h (q.window.index i) = some (.normal none,h))
    (tail : Realized q h s hi out) : Realized q h s lo out := by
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

theorem restore (base : ordinary q.ops) (ok : skipped q h lo hi = true)
    (tail : Realized q h s hi out) : Realized q h s lo out := by
  obtain ⟨start,stop,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  exact fill start stop (fun _ => probe_missing base ok) tail

theorem path_sound (base : ordinary q.ops) (ok : path q h s pos keys = some out) :
    Realized q h s pos out := by
  induction keys generalizing h s pos with
  | nil =>
    rw [path] at ok
    split at ok
    · next empty =>
      cases ok
      exact restore base empty ⟨_,.done (Nat.not_lt.mpr (Nat.le_refl _)),rfl⟩
    · cases ok
  | cons n ns ih =>
    obtain ⟨_,checked,rest⟩ := Assign.bind_some_iff.mp ok
    have yes : (skipped q h pos n && decide (n < q.length)) = true := by
      by_cases a : (skipped q h pos n && decide (n < q.length)) = true
      · exact a
      · rw [guard,ite_eq_right a] at checked
        cases checked
    obtain ⟨gap,inside⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨tick,ran,tail⟩ := Assign.bind_some_iff.mp rest
    apply restore base gap
    cases which : nextStep tick.result with
    | finish v =>
      rw [which] at tail
      cases tail
      exact ⟨_,.stop (of_decide_eq_true inside) ran which,rfl⟩
    | advance next =>
      rw [which] at tail
      obtain ⟨r,later,eq⟩ := ih tail
      exact ⟨_,.more (of_decide_eq_true inside) ran which later,eq⟩

end JsProof.Objects.ArrayCallback.Gap
