import ObjectRegExpWordNext

/-! Complete result sequences. The validation check requires one done
result after the expected matches, rejecting both extra and missing
validators. Every representable subject has exactly one finite sequence. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Strings.WordPattern
open Values (Text)
open RegExpIteration (Match)
open ArraySearch (limit)

def validate (g : Bool) (s : Text) (c : Cursor) : List Match → Bool
  | [] => decide ((resume g s c).item = .undefined)
  | m :: rest =>
    let r := resume g s c
    decide (r.item = .result m) && validate g s r.after rest

inductive Complete (g : Bool) (s : Text) : Cursor → List Match → Prop where
  | stop : Step g s c r → r.item = .undefined → Complete g s c []
  | more : Step g s c r → r.item = .result m → Complete g s r.after xs →
      Complete g s c (m :: xs)

variable {g : Bool} {s : Text} {c : Cursor}

theorem validate_iff (small : s.length ≤ limit) (valid : c.valid g s) :
    validate g s c xs = true ↔ Complete g s c xs := by
  induction xs generalizing c with
  | nil =>
    rw [validate,decide_eq_true_eq]
    constructor
    · exact fun no => .stop ((resume_iff small valid).mp rfl) no
    · intro proof
      cases proof with
      | stop run done => rw [(resume_iff small valid).mpr run];exact done
  | cons m rest ih =>
    have next := (resume_iff small valid).mp rfl
    change (decide ((resume g s c).item = .result m) &&
      validate g s (resume g s c).after rest) = true ↔ _
    rw [Bool.and_eq_true,decide_eq_true_eq,ih next.stable]
    constructor
    · exact fun pair => .more next pair.1 pair.2
    · intro proof
      cases proof with
      | more run item tail =>
        rw [(resume_iff small valid).mpr run]
        exact ⟨item,tail⟩

theorem Complete.unique (small : s.length ≤ limit) (valid : c.valid g s)
    (a : Complete g s c xs) (b : Complete g s c ys) : xs = ys := by
  induction a generalizing ys with
  | stop e no =>
    cases b with
    | stop => rfl
    | more p yes =>
      cases ((resume_iff small valid).mpr p).symm.trans ((resume_iff small valid).mpr e)
      cases no.symm.trans yes
  | more e yes _ ih =>
    cases b with
    | stop p no =>
      cases ((resume_iff small valid).mpr p).symm.trans ((resume_iff small valid).mpr e)
      cases no.symm.trans yes
    | more p yes' tail =>
      cases ((resume_iff small valid).mpr p).symm.trans ((resume_iff small valid).mpr e)
      cases yes.symm.trans yes'
      exact congrArg (List.cons _) (ih e.stable tail)

theorem finite (fuel : Nat) (room : s.length ≤ n+fuel) :
    ∃ xs, Complete g s (.ready n) xs := by
  induction fuel generalizing n with
  | zero =>
    have absent : Missing s n := by
      intro i u hit
      exact (Nat.not_lt_of_ge (Nat.le_trans room hit.start)) hit.atIndex.bound
    exact ⟨[],.stop (.absent absent) rfl⟩
  | succ fuel ih =>
    cases found : scan n s with
    | none => exact ⟨[],.stop (.absent (missing_iff.mp found)) rfl⟩
    | some pair =>
      obtain ⟨i,u⟩ := pair
      have pos := scan_iff.mp found
      cases g with
      | false =>
        exact ⟨[single s i u],.more (.present pos) rfl (.stop .finished rfl)⟩
      | true =>
        have bound : s.length ≤ i+1+fuel := by
          rw [Nat.add_right_comm i 1 fuel]
          exact Nat.le_trans room (Nat.succ_le_succ (Nat.add_le_add_right pos.start fuel))
        obtain ⟨xs,proof⟩ := ih bound
        exact ⟨single s i u :: xs,.more (.present pos) rfl proof⟩

theorem exactly_one (small : s.length ≤ limit) (g : Bool) :
    ∃ xs, validate g s (.ready 0) xs = true ∧
      ∀ ys, validate g s (.ready 0) ys = true → xs = ys := by
  obtain ⟨xs,run⟩ := finite (g := g) s.length (n := 0) (Nat.le_add_left _ _)
  have same := validate_iff (g := g) small (initial g s) (xs := xs)
  exact ⟨xs,same.mpr run,fun _ proof => run.unique small (initial _ _)
    ((validate_iff small (initial _ _)).mp proof)⟩

end JsProof.Objects.Strings.WordPattern
