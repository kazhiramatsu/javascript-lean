import JModelArrayShortenMove

/-!
Run any part of the cached schedule and continue from the resulting
live row. Even when shortening removed an entire suffix, the schedule
uses the length captured before conversion.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ShortenMove
open Objects
open ArrayRange (Copy)
open Test262.ArrayShorten (Fixture Trial Memory initial shorter ops plan)
open Arrays.Shorten (Row)
variable {h : Memory} {s : Fixture} {t : Trial} {c : Copy}

def schedule (s : Fixture) (t : Trial) :=
  Copy.make s.size (ArrayEdit.relative s.size (.natural t.target))
    (ArrayEdit.relative s.size (.natural s.start)) s.size

def jobs (c : Copy) (indices : List Nat) : List ArrayRange.Action :=
  indices.map fun j => .edit (.move 0 (c.source+j) (c.target+j))

def result (c : Copy) (h : Memory) (indices : List Nat) : Memory :=
  indices.foldl (fun u j => {u with extra := moved u.extra (c.source+j) (c.target+j)}) h

theorem result_append (c : Copy) (h : Memory) (xs ys : List Nat) :
    result c h (xs ++ ys) = result c (result c h xs) ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons a rest ih => exact ih _

theorem small {j n : Nat} (mem : j ∈ List.range n) : j < n := by
  induction n with
  | zero => cases mem
  | succ n ih =>
    rw [List.range_succ] at mem
    rcases List.mem_append.mp mem with hit | endPos
    · exact Nat.lt_succ_of_lt (ih hit)
    · cases endPos with
      | head => exact Nat.lt_succ_self _
      | tail _ no => cases no

theorem inside (bounds : s.Valid) {j : Nat} (mem : j ∈ (schedule s t).order) :
    (schedule s t).source+j < Arrays.maxLength ∧ (schedule s t).target+j < Arrays.maxLength := by
  have count : j < (schedule s t).count := by
    rw [Copy.order] at mem
    cases eq : (schedule s t).backward with
    | false => rw [eq] at mem; exact small mem
    | true => rw [eq] at mem; exact small (List.mem_reverse.mp mem)
  have fit : s.size ≤ Arrays.maxLength := Nat.max_le.mpr ⟨by decide,bounds.1⟩
  have both := Copy.bounds (n := s.size) (target := (schedule s t).target)
    (start := (schedule s t).source) (stop := s.size) count
  rw [Nat.add_comm _ j,Nat.add_comm (schedule s t).target j]
  exact ⟨Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub both.1) fit,
    Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub both.2) fit⟩

theorem execute (s : Fixture) {xs : List Nat}
    (fits : ∀ j ∈ xs, c.source+j < Arrays.maxLength ∧ c.target+j < Arrays.maxLength) :
    RangeWalk.Run (ops s) h (jobs c xs) (.normal (),result c h xs) := by
  apply RangeWalk.run_iff.mpr
  induction xs generalizing h with
  | nil => exact .done
  | cons a tail ih =>
    obtain ⟨read,write⟩ := fits a (.head _)
    exact .more (live s read write) (ih fun j mem => fits j (.tail _ mem))

theorem segments (bounds : s.Valid) (h : Memory) {xs ys : List Nat}
    (cut : (schedule s t).order = xs ++ ys) :
    let c := schedule s t
    let middle := result c h xs
    RangeWalk.Run (ops s) h (jobs c xs) (.normal (),middle) ∧
      RangeWalk.Run (ops s) middle (jobs c ys) (.normal (),result c h c.order) := by
  have fits : ∀ j ∈ xs ++ ys, (schedule s t).source+j < Arrays.maxLength ∧
      (schedule s t).target+j < Arrays.maxLength := fun _ mem => inside bounds (cut.symm ▸ mem)
  dsimp only
  rw [cut,result_append]
  exact ⟨execute s (fun _ mem => fits _ (List.mem_append.mpr (.inl mem))),
    execute s (fun _ mem => fits _ (List.mem_append.mpr (.inr mem)))⟩

def finish (s : Fixture) (t : Trial) :=
  result (schedule s t) (shorter s (initial s t)) (schedule s t).order

theorem run (bounds : s.Valid) (t : Trial) :
    RangeWalk.Run (ops s) (shorter s (initial s t)) (plan s t).script (.normal (),finish s t) :=
  execute (c := schedule s t) (xs := (schedule s t).order) s fun _ mem => inside bounds mem

end JsProof.JSCert.Registered.ShortenMove
