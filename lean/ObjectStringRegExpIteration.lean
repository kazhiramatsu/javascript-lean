import ObjectStringRegExpNext

/-! An iterator comparison has exactly one yielding next per validator
and one final done result with an undefined value. For an empty pattern
this includes both outer gaps and every gap between UTF-16 code units. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.RegExpIteration
open Values (Text)
open ArraySearch (limit)

inductive Validates (s q : Text) : Cursor → List Match → Prop where
  | complete : next s q c = (.undefined,.done) → Validates s q c []
  | yieldOne : next s q c = (.result m,t) → Validates s q t rest →
      Validates s q c (m :: rest)

variable {s q : Text} {xs ys : List Match} {c : Cursor}

theorem Validates.unique (a : Validates s q c xs) (b : Validates s q c ys) :
    xs = ys := by
  induction a generalizing ys with
  | complete last =>
    cases b with
    | complete => rfl
    | yieldOne step _ => rw [last] at step; cases step
  | yieldOne step _ ih =>
    cases b with
    | complete last => rw [step] at last; cases last
    | yieldOne step' rest =>
      cases step.symm.trans step'
      exact congrArg (List.cons _) (ih rest)

theorem boundary_not_finite (long : s.length = limit) :
    ¬ Validates s [] (.ready (limit+1)) xs := by
  induction xs with
  | nil =>
    intro proof
    cases proof with
    | complete last => rw [boundary long] at last; cases last
  | cons _ _ ih =>
    intro proof
    cases proof with
    | yieldOne step tail =>
      rw [boundary long] at step
      cases step
      exact ih tail

theorem safe_next (short : s.length < limit)
    (hit : Occurrence.At s q i) : Replacement.next q i ≤ limit := by
  rw [← advance_eq,advance]
  split
  · exact Nat.le_trans (Nat.succ_le_succ (Occurrence.bounded hit)) short
  · exact Nat.le_trans hit.1 (Nat.le_of_lt short)

theorem validates (short : s.length < limit) (letters : q.all LiteralPattern.plain = true)
    (small : n ≤ limit) (trace : Replacement.Matches s q .all n indices) :
    Validates s q (.ready n) (indices.map (observed s q)) := by
  induction indices generalizing n with
  | nil =>
    cases trace with
    | done absent =>
      exact .complete (finish small letters (fun i lo matchAt =>
        absent i lo ((plain letters).mp matchAt)))
  | cons i is ih =>
    cases trace with
    | more first rest =>
      exact .yieldOne (emit small letters ((first_iff letters).mpr first))
        (ih (safe_next short first.2.1) rest)

def results (s q : Text) : List Match :=
  (Replacement.positions .all s q).map (observed s q)

theorem validates_iff (short : s.length < limit) (letters : q.all LiteralPattern.plain = true) :
    results s q = xs ↔ Validates s q (.ready 0) xs := by
  have run : Validates s q (.ready 0) (results s q) :=
    validates short letters (Nat.zero_le _) (Replacement.correct ..)
  exact ⟨fun hit => hit ▸ run,fun proof => run.unique proof⟩

theorem gaps (s : Text) : (results s []).length = s.length + 1 := by
  rw [results,List.length_map,Replacement.empty_count]

end JsProof.Objects.Strings.RegExpIteration
