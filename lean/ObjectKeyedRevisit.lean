import ObjectKeyedForEach

/-!
For an idealized unbounded store, repeated deletion and re-addition of
the current Set element can prevent termination. This conclusion does
not depend on the executable evaluator's budget.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

variable {S E : Type} {read : S → Option Table} {callback : Callback S E}
  {s : S} {i : Nat} {r : History S E}

theorem no_finish (pending : S → Nat → Prop)
    (step : ∀ a n, pending a n → ∃ xs e j t, read a = some xs ∧
      Advanced xs (.openAt n) (.yield e j) ∧ callback a e = some (none,t) ∧ pending t j)
    (initial : pending s i) : ¬ ForEach read callback s i r := by
  intro ok
  induction ok with
  | finish table endOf =>
    obtain ⟨_,_,_,_,same,live,_,_⟩ := step _ _ initial
    cases Option.some.inj (table.symm.trans same)
    cases (advance_iff.mpr endOf).symm.trans (advance_iff.mpr live)
  | abrupt table yieldFail failed =>
    obtain ⟨_,_,_,_,same,live,next,_⟩ := step _ _ initial
    cases Option.some.inj (table.symm.trans same)
    cases (advance_iff.mpr yieldFail).symm.trans (advance_iff.mpr live)
    cases Option.some.inj (failed.symm.trans next)
  | more table yielded ran _ ih =>
    obtain ⟨_,_,_,_,same,live,next,pending⟩ := step _ _ initial
    cases Option.some.inj (table.symm.trans same)
    cases (advance_iff.mpr yielded).symm.trans (advance_iff.mpr live)
    cases Option.some.inj (ran.symm.trans next)
    exact ih pending

def rotating (k : Value) : Nat → Table
  | 0 => [some ⟨k,k⟩]
  | n+1 => none::rotating k n

def rotate (k : Value) (xs : Table) := write k k (erase k xs)
def rotatingStep (k : Value) : Callback Table Unit := fun xs _ => some (none,rotate k xs)

theorem rotate_next (k : Value) (i : Nat) : rotate k (rotating k i) = rotating k (i+1) := by
  unfold rotate
  induction i with
  | zero => rw [rotating,erase,ite_eq_left rfl];rfl
  | succ n ih => exact congrArg (List.cons none) ih

theorem rotating_live (k : Value) (i : Nat) :
    Advanced (rotating k i) (.openAt i) (.yield ⟨k,k⟩ (i+1)) := by
  have tail : (rotating k i).drop i = [some ⟨k,k⟩] := by
    induction i with
    | zero => rfl
    | succ n ih => exact ih
  apply Advanced.live (n := 0)
  rw [tail]
  exact .head

theorem rotating_set (reg : Registered) (owner : ObjectId) {k : Value}
    (key : keyFor reg .set k = some k) (n : Nat) :
    Valid reg .set (rotating k n) ∧ size (rotating k n) = 1 ∧
    Executes reg .set owner (rotating k n) (.remove k)
      ⟨.normal (.primitive (.flag true)),erase k (rotating k n)⟩ ∧
    Executes reg .set owner (erase k (rotating k n)) (.store k .undef)
      ⟨.normal (.object owner),rotating k (n+1)⟩ := by
  have properties : Valid reg .set (rotating k n) ∧ size (rotating k n) = 1 ∧
      lookup k (rotating k n) = some k := by
    induction n with
    | zero =>
      refine ⟨⟨⟨key,fun _ => rfl⟩,rfl,True.intro⟩,rfl,?_⟩
      rw [rotating,lookup,ite_eq_left rfl]
    | succ _ ih => exact ih
  refine ⟨properties.1,properties.2.1,?_,?_⟩
  · exact .erased key properties.2.2
  · rw [← rotate_next]
    exact .stored key

theorem rotating_never (k : Value) (r : History Table Unit) :
    ¬ ForEach some (rotatingStep k) (rotating k 0) 0 r := by
  apply no_finish (fun xs n => xs = rotating k n) _ rfl
  rintro _ n rfl
  exact ⟨_,_,_,_,rfl,rotating_live k n,rfl,rotate_next k n⟩

theorem rotating_none (k : Value) (fuel : Nat) :
    walk some (rotatingStep k) (rotating k 0) 0 fuel = none := by
  cases hit : walk some (rotatingStep k) (rotating k 0) 0 fuel with
  | none => rfl
  | some r => exact False.elim (rotating_never k r (walk_sound hit).1)

end JsProof.Objects.Keyed
