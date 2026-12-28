import ObjectRegExpSweep

/-! The trace includes a final failed call even for an empty
subject. A global loop that starts at zero consumes exactly one
unit per successful iteration. Retries do not execute the body. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSweep
open Values (Text)
open RegExpCore (Hit Class)
open ArraySearch (limit)

inductive Trace (c : Class) (s : Text) : Nat → List Hit → Prop
  | done : (code c true).Selected s (.ofNat i) none → Trace c s i []
  | next : (code c true).Selected s (.ofNat i) (some a) → i < a.stop.index →
      a.stop.index ≤ s.length → Trace c s a.stop.index rest → Trace c s i (a :: rest)

variable {s : Text} {c : Class} {i : Nat} {xs : List Hit}

theorem trace (small : s.length ≤ limit) (start : i ≤ s.length)
    (ok : sweep c i (s.drop i) = xs) : Trace c s i xs := by
  induction xs generalizing i with
  | nil =>
    have seen := stateful small start c
    rw [ok] at seen
    exact .done seen
  | cons a rest ih =>
    have seen := stateful small start c
    rw [ok] at seen
    obtain ⟨j,v,tail,before,width,drop,_,eq,more⟩ := one ok
    rw [List.length_drop,Nat.add_sub_cancel' start,List.length_cons,Nat.add_succ,
      ← Nat.succ_add] at width
    have bound : j+1 ≤ s.length :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq width)
    rw [List.drop_drop,Nat.add_sub_cancel' before] at drop
    subst a
    refine .next seen (Nat.succ_le_succ before) bound (ih bound ?_)
    change sweep c (j+1) (s.drop (j+1)) = rest
    rw [← List.drop_drop,drop]
    exact more

theorem complete (c : Class) (small : s.length ≤ limit) :
    Trace c s 0 (sweep c 0 s) ∧ (sweep c 0 s).length = count c s :=
  ⟨trace small (Nat.zero_le _) rfl,counted ..⟩

theorem Trace.unique (left : Trace c s i xs) (right : Trace c s i ys) : xs = ys := by
  induction left generalizing ys with
  | done no =>
    cases right with
    | done => rfl
    | next yes => cases (RegExpCore.seek_iff.mpr no).symm.trans (RegExpCore.seek_iff.mpr yes)
  | next first _ _ _ ih =>
    cases right with
    | done no => cases (RegExpCore.seek_iff.mpr no).symm.trans (RegExpCore.seek_iff.mpr first)
    | next other _ _ tail =>
      cases Option.some.inj ((RegExpCore.seek_iff.mpr first).symm.trans
        (RegExpCore.seek_iff.mpr other))
      exact congrArg _ (ih tail)

theorem zero : count c s = 0 ↔ (code c false).Selected s n none := by
  have seen := plain c s n
  rw [← counted c s 0]
  cases result : sweep c 0 s with
  | nil => rw [result] at seen;exact ⟨fun _ => seen,fun _ => rfl⟩
  | cons a xs =>
    rw [result] at seen
    constructor
    · intro eq;cases eq
    · intro no
      cases (RegExpCore.seek_iff.mpr no).symm.trans (RegExpCore.seek_iff.mpr seen)

end JsProof.Objects.RegExpSweep
