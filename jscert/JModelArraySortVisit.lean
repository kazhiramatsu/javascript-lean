import JModelArraySortCore

/-!
Each successful visit transfers both the heap and the collected values.
The labels are successive indices even when the accumulator remains
unchanged at a missing property. They can be split at any occurrence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.SortPhases
open Flow Objects.ArraySort
abbrev Cursor (S : Type) := Objects.Heap S × List Objects.Value
variable {S : Type} {ops : Ops S} {p : Objects.ArraySort.Plan}
  {h t : Objects.Heap S} {k n : Nat} {xs ys : List Objects.Value}

def indices (k : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => k :: indices (k+1) n

def Visit (ops : Ops S) (p : Objects.ArraySort.Plan) (s : Cursor S) (k : Nat) (t : Cursor S) :=
  k < p.length ∧ VM.Trace Linear.expansion
    (VM.start (SortSchedule.advance (ArrayMethods.range ops.range) p k s.2) s.1)
    (VM.start (.done (.normal t.2)) t.1)

theorem visit_iff : Visit ops p (h,xs) k (t,ys) ↔
    k < p.length ∧ advance ops p h k xs = some (.normal ys,t) :=
  and_congr_right fun _ =>
    Effect.Implements.trace (SortSchedule.advance_iff (ArrayMethods.range_ok _) p k xs)

theorem visits_iff : Visits ops p h k xs (.normal ys,t) n ↔
    Series.Path (Visit ops p) (h,xs) (indices k n) (t,ys) ∧ ¬ k+n < p.length := by
  induction n generalizing k h xs with
  | zero =>
    rw [indices,Series.empty]
    constructor
    · intro ok
      cases ok with
      | done finished => exact ⟨rfl,finished⟩
    · rintro ⟨equal,finished⟩
      cases equal
      exact .done finished
  | succ n ih =>
    rw [indices,Series.cons]
    have bound : k + (n+1) = k+1+n := (Nat.succ_add k n).symm
    rw [bound]
    constructor
    · intro ok
      cases ok with
      | more inside hit tail =>
        obtain ⟨path,done⟩ := ih.mp tail
        exact ⟨⟨_,visit_iff.mpr ⟨inside,hit⟩,path⟩,done⟩
    · rintro ⟨⟨⟨u,vs⟩,head,tail⟩,finished⟩
      obtain ⟨inside,hit⟩ := visit_iff.mp head
      exact .more inside hit (ih.mpr ⟨tail,finished⟩)

theorem path_iff : Collected ops p h ys t n ↔ n = p.length ∧
    Series.Path (Visit ops p) (h,[]) (indices 0 n) (t,ys) := by
  constructor
  · intro ok
    exact ⟨ok.1,(visits_iff.mp (collected_iff.mp ok)).1⟩
  · rintro ⟨rfl,path⟩
    exact collected_iff.mpr (visits_iff.mpr ⟨path,by rw [Nat.zero_add]; exact Nat.lt_irrefl _⟩)

end JsProof.JSCert.Registered.SortPhases
